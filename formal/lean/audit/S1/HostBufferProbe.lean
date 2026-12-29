import HostBufferWP
import HostFixedWP
import HostLiveInputs
import DataBytes

/-! Run each sampled output call twice on a synthetic typed
    store. Compare its status, bytes, effect, generated hypotheses, names
    and the values assigned to all five names after both replies.
    Fixed windows use a synthetic, tuple-sensitive observation for
    exactly this operation and input. These are instruction tests with
    no premise of entry reachability or implementation of the host. -/
open Makoto.S1 Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def program (path : String) : IO Schema.Program := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some tree := Raw.jsonAt (bytes.length+1) bytes | failCase "Core JSON"
  unless Windows.CoreBytes.encode (bytes.length+1) tree == some (Raw.packQuick bytes) do
    failCase "noncanonical Core"
  let some p := Schema.decode tree | failCase "Core"
  return p

open Goal HostLive

mutual
private def gather : List Stmt → List Stmt
  | [] => []
  | x::xs => x :: (nested x ++ gather xs)
private def nested : Stmt → List Stmt
  | ⟨.If _ yes no,_,_⟩ => gather yes ++ gather no
  | ⟨.While head _ _ _ body _,_,_⟩ => gather head ++ gather body
  | ⟨.Switch _ arms,_,_⟩ => branches arms
  | _ => []
private def branches : List SwitchArm → List Stmt
  | [] => []
  | ⟨_,body⟩::ts => gather body ++ branches ts
end

open HostQuestions

private def isBytes (x : Image) (bs : Host.Bytes) : Bool :=
  match x with
  | .node .list xs =>
    xs.length == bs.length && (xs.zip bs).all fun (v,b) =>
      match v with
      | .node (.int z) [] => z == (b.val : Int)
      | _ => false
  | _ => false

private def isStatus (x : Image) (z : Int) : Bool :=
  match x with
  | .node (.int v) [] => v == z
  | _ => false

private def status : Host.Range → Int
  | .zero => 0
  | .fixed k => k
  | _ => 1

/-- Read only the literal and prefix forms in the three decoded
    observation tuples. Fail on any other term. -/
private def literal : Term → Option (List Image)
  | .nil => some []
  | .cons (.int z) tail => do return .int z :: (← literal tail)
  | _ => none

private def observed (ρ : Valuation) : Term → Option Image
  | .var x => some (ρ x)
  | .int z => some (.int z)
  | .node _ .list parts => do return .node .list (← literal parts)
  | .part (.var x) (.int 0) (.int n) => do
    let .node .list xs := ρ x | none
    return .node .list (Goal.slice xs 0 n)
  | _ => none

private def matchesInput : Image → HostLive.Input → Bool
  | x,.bytes bs => isBytes x bs
  | x,.scalar z => isStatus x z

private def expectedFacts (p : Schema.Program) (op : HostOp) (ts : List Term)
    (current result old fresh : Term) (ρ : Valuation) (inputs : HostLive.Inputs)
    (obs : Host.Observe HostLive.Inputs) (label : String) : IO (List Term) := do
  if let .fixed k := (HostDispatch.response op).2 then
    let some args := Fixed.tuple op ts | failCase s!"tuple {label}"
    let some xs := args.mapM (observed ρ) | failCase s!"read tuple {label}"
    unless xs.length == inputs.length && !inputs.isEmpty &&
        (xs.zip inputs).all (fun (x,i) => matchesInput x i) do failCase s!"arguments {label}"
    let j := Fixed.slot p op
    let m := Fixed.extend p obs ⟨fun _ _ => .unit,fun _ _ => False⟩
    unless (p.specFns[j]?).isNone &&
        Fixed.symbol p j == some ("Makoto.V2.Host." ++ HostSignatures.name op) &&
        isBytes (m.value j xs) (List.replicate k 92) && isBytes (m.value j []) [] do
      failCase s!"observation {label}"
    let eqn := (Term.int 0).le result |>.imp (fresh.eq (.app j (chain args)))
    return (Fixed.status result k) ::
      (windowTerms old current result (.int 0) (.int k) fresh ++ [eqn])
  let some range := Status.expected op ts current result | failCase s!"status {label}"
  let some (left,right) := endpoints ts current (HostDispatch.response op).2 |
    failCase s!"endpoints {label}"
  return range :: windowTerms old current result left right fresh

private def simulate (p : Schema.Program) (f g : Func) (stmt : Stmt) (args : List Arg)
    (dst l : Nat) (op : HostOp) (s : Store) (label : String) : IO Unit := do
  let some slot := f.locals[l]? | failCase label
  let some init := prepare p f s stmt.kind | failCase s!"prepare {label}"
  let (lo,hi) := Host.bounds init.call init.initial
  unless 0 ≤ lo && lo < hi && hi ≤ (init.old.length : Int) do failCase s!"bad window {label}"
  let width := (hi-lo).toNat
  let success := status (Host.shape init.call.op).status
  let grants := (HostSignatures.effects op).map HostDispatch.lower
  let obs : Host.Observe HostLive.Inputs := fun which xs =>
    if which = init.call.op ∧ xs = init.call.inputs then List.replicate width 92 else []
  let terms := f.locals.zipIdx.map fun (d,j) =>
    if (s.locals[j]?).any (·.live) then some (Term.var (.free j d.ty)) else none
  let prior : Sym := {cur := terms, facts := [.prop true]}
  let mut σ := prior
  let mut ρ : Valuation := fun name => match name with
    | .free i _ => image (s.locals[i]?.getD empty)
    | _ => .unit
  let mut vers := List.replicate f.locals.length 0
  let mut n := f.locals.length
  let mut world := Effects.World.finite [some 17]
  let mut before := s
  let mut buf := init.old
  let mut ver := 0
  for (code,b) in [(-4095,91),(success,92)] do
    let some site := prepare p f before stmt.kind | failCase s!"repeat {label}"
    unless site.slot == some l && site.dst == dst && site.old == buf do failCase s!"slot {label}"
    let some o := HostQuestions.stmt p f [] none stmt n vers σ | failCase s!"symbolic {label}"
    let some τ := o.next | failCase s!"no successor {label}"
    let some ts := HostQuestions.inputs p f σ g 0 g.params args | failCase s!"inputs {label}"
    let some old := σ.at l | failCase s!"old {label}"
    let result := Term.var (.free n (.Int .I64))
    let current := Term.var (.free (n+1) byteSlice)
    let fresh := Term.var (.free (n+2) byteSlice)
    let some ws := wf p byteSlice current | failCase s!"buffer type {label}"
    let more ← expectedFacts p op ts current result old fresh ρ site.call.inputs obs label
    let ib := if l < dst then n+3 else n+4
    let iz := if dst < l then n+3 else n+4
    let bytes' := Term.var (.free ib slot.ty)
    let code' := Term.var (.free iz (.Int .I64))
    let expected := σ.facts ++ [result.range .I64] ++ ws ++ [current.len.eq old.len] ++
      more ++ [bytes'.eq current,code'.eq result]
    let bv : Var := ⟨ib,slot.ty,.version l ver⟩
    let zv : Var := ⟨iz,.Int .I64,.version dst ver⟩
    let names := σ.binders ++ [⟨n,.Int .I64,.reply stmt.site⟩,⟨n+1,byteSlice,.final stmt.site 0⟩,
      ⟨n+2,byteSlice,.window stmt.site⟩] ++ (if l < dst then [bv,zv] else [zv,bv])
    let places := (σ.cur.set l (some bytes')).set dst (some code')
    unless σ.low n && τ.low (n+5) && o.used == 5 && o.goals.isEmpty && o.exits.isEmpty &&
        decide (τ.facts = expected ∧ τ.cur = places ∧ τ.binders = names) &&
        o.vers == (vers.set l (ver+1)).set dst (ver+1) do failCase s!"successor {label}"
    let written : Host.Bytes := List.replicate width b
    let some (out,next) := HostLive.step p f stmt.kind obs before world ⟨code,written⟩ |
      failCase s!"reply {label}"
    let updated := buf.take lo.toNat ++ written ++ buf.drop hi.toNat
    let locals := (before.locals.set l (encode updated)).set dst (number code .I64)
    unless typed p f out && out.locals == locals && out.inventory == before.inventory &&
        out.tickets == before.tickets && next.history == world.history ++ grants &&
        next.cursor == world.cursor && next.input 0 == some 17 &&
        next.stdout.isEmpty && next.stderr.isEmpty do failCase s!"concrete reply {label}"
    let ρ' := withVersions ρ f n dst l ⟨code,updated⟩ written
    unless isStatus (ρ' (.free n (.Int .I64))) code &&
        isBytes (ρ' (.free (n+1) byteSlice)) updated &&
        isBytes (ρ' (.free (n+2) byteSlice)) written &&
        isBytes (ρ' (.free ib slot.ty)) updated &&
        isStatus (ρ' (.free iz (.Int .I64))) code do failCase s!"fresh names {label}"
    before := out
    world := next
    buf := updated
    ρ := ρ'
    σ := τ
    n := n+5
    ver := ver+1
    vers := o.vers
  -- Check changed clauses, dispatch, permission, loans, stale tickets
  -- and malformed completions independently at each original call.
  let base := f.locals.length
  let versions := List.replicate base 0
  let check := fun q c call u => HostQuestions.stmt q c [] none call base versions u
  let range :: frame :: tail := g.ensures | failCase s!"contract {label}"
  let bad := {frame with prop := {frame.prop with kind := .Bool false}}
  let mut edits := [[range],[frame],[frame,range],[bad,frame],[range,bad]]
  let mut third := ({f with effects := []},stmt.kind)
  if let .fixed _ := (HostDispatch.response op).2 then
    let [equation] := tail | failCase s!"observation clause {label}"
    edits := [[range,frame],[range,equation],[frame,equation],[frame,range,equation],
      [bad,frame,equation],[range,bad,equation],[range,frame,bad]]
    -- These three declarations have no caller effect to remove.
    third := (f,.Call (some dst) (.Fn init.callee) args.dropLast [])
    let some j := p.specFns.findIdx? (Fixed.projection op) | failCase s!"projection {label}"
    let some spec := p.specFns[j]? | failCase s!"missing projection {label}"
    let q := {p with specFns := p.specFns.set j {spec with isPublic := true}}
    if (check q f stmt prior).isSome then failCase s!"public projection {label}"
    for (z,byte) in [(success,93),(0,92)] do
      if (HostLive.step p f stmt.kind obs s (Effects.World.finite [])
          ⟨z,List.replicate width byte⟩).isSome then failCase s!"invalid observation {label}"
  else unless tail.isEmpty do failCase s!"new clause {label}"
  for cs in edits do
    let q := {p with fns := p.fns.set init.callee {g with ensures := cs}}
    if (check q f stmt prior).isSome then failCase s!"bad clause {label}"
  let wrong := StmtKind.Call (some base) (.Fn init.callee) args []
  let shared := args.map fun arg => match arg with | .Mut q => .Shared q | _ => arg
  let loan := StmtKind.Call (some dst) (.Fn init.callee) shared []
  for (caller,k) in [(f,wrong),(f,loan),third] do
    if (check p caller {stmt with kind := k} prior).isSome ||
        (prepare p caller s k).isSome then failCase s!"bad dispatch {label}"
  if (check p f stmt {prior with cur := prior.cur.set l none}).isSome then
    failCase s!"missing symbolic buffer {label}"
  for badSlot in [l,dst] do
    let stale := {s with tickets := Data.Ticket.mk l [] badSlot init.old.length 0 :: s.tickets}
    if (prepare p f stale stmt.kind).isSome then failCase s!"stale ticket {label}"
  if (prepare p f {s with locals := s.locals.set dst (boxed 3 unit)} stmt.kind).isSome then
    failCase s!"overwritten owner {label}"
  for (z,size) in [(-4096,width),(9223372036854775808,width),(-1,width-1),(success,width+1)] do
    if (HostLive.step p f stmt.kind obs s (Effects.World.finite [])
        ⟨z,List.replicate size 91⟩).isSome then failCase s!"bad completion {label}"

private def inspect (path name : String) (whole count offset fixed : Nat) : IO Unit := do
  let p ← program path
  unless p.package == name do failCase s!"expected {name}"
  let mut allSites := 0
  let mut counted := 0
  let mut shifted := 0
  let mut seen : List HostOp := []
  for f in p.fns do
    let some code := f.body | continue
    for stmt in gather code do
      let .Call (some dst) (.Fn i) args [] := stmt.kind | continue
      let some g := p.fns[i]? | failCase "expected callee"
      let some (.Host op) := g.intrinsic | continue
      let kind := (HostDispatch.response op).2
      if kind = .absent then continue
      let label := s!"{p.package} {f.name.name} {stmt.site} {g.name.name}"
      let s := Trial.initial f dst args
      let some a := prepare p f s stmt.kind | failCase s!"prepare {label}"
      let some l := a.slot | failCase s!"missing buffer {label}"
      unless typed p f s && a.callee == i && a.op == op && l != dst do failCase s!"site {label}"
      simulate p f g stmt args dst l op s label
      match kind with
      | .all => allSites := allSites + 1
      | .count => counted := counted + 1
      | .offset => shifted := shifted + 1
      | .fixed _ => seen := op :: seen
      | _ => failCase s!"new window kind {label}"
  unless allSites == whole && counted == count && shifted == offset &&
      seen.length == fixed do failCase s!"site count {name}"
  if fixed != 0 then
    unless seen.contains .X25519Public && seen.contains .Argon2id && seen.contains .BlsSign do
      failCase s!"operation set {name}"
  let sites := whole + count + offset + fixed
  IO.println s!"{name} {sites} buffer calls, {2*sites} replies, {19*sites + 5*fixed} rejections"

def main (args : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := args | failCase "expected Gate, Files, Echo, TLS and Crypto"
  inspect gate "gate" 0 1 0 0
  inspect files "files" 2 0 1 0
  inspect echo "echo" 2 0 1 0
  inspect tls "tls" 9 0 2 0
  inspect crypto "crypto" 0 0 0 3
