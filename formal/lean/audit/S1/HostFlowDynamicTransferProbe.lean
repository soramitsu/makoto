import HostFlowDynamicTransferRefusal

/-! Two consumer layouts call one producer, on opposite sides of it
    in declaration order. Equal logical arguments have distinct owners.
    The selected grant is the third allocation. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow Dynamic.Declared.Split.Plan
open CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open HostReserve.Shared
open HostReserve.Shared.Export (make leave)
namespace TransferControls
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def iface : SharedHeap.Interface := ⟨.Box (.Int .I64),"Box<i64>"⟩
private def handle : Schema.Ty := .Shared iface.ty
private def opt : Schema.Ty := .Option handle
private def clause (s : Spec) : Clause := ⟨s,.Inline,span⟩
private def boolean (b : Bool) : Spec := ⟨.Bool b,.Bool,span⟩
private def localAt (j : Nat) : Spec := ⟨.Local j,iface.ty,span⟩
private def oldAt (j : Nat) : Spec := ⟨.Old (localAt j),iface.ty,span⟩
private def equal (x y : Spec) : Spec := ⟨.Binary .Eq x y,.Bool,span⟩
private def relation := clause (equal (localAt 0) (localAt 1))
private def release (d : Nat) : StmtKind := .Drop ⟨d,[]⟩
private def write (ops : List StmtKind) (site : Nat) : Block :=
  ops.zipIdx.map fun x => Stmt.mk x.1 (site+x.2) span

private def body (name : String) (extra : List Schema.Ty) (ty : Schema.Ty) (code : Block)
    (pre post : List Clause) : Func :=
  let types := [iface.ty,iface.ty,iface.ty] ++ extra
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"transfer",name⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],
    ty,locals,pre,post,none,[],[.Alloc],some code,none,false,span⟩

private def producer (edit : Nat) : Func :=
  let request := make 3 0 (if edit == 11 then 2 else 1)
  let ops := [make 3 0 0,make 4 0 2,release 3,request,release 4,leave 3]
  let pre := match edit with
    | 5 => [clause (equal (localAt 1) (localAt 2))]
    | 6 => [relation,clause (boolean false)]
    | 7 => [clause (equal (localAt 0) (localAt 97))]
    | _ => [relation]
  let binder : Schema.Binder := ⟨9,"payload",handle,none⟩
  let x : Spec := ⟨.Bound (if edit == 8 then 8 else 9),handle,span⟩
  let grant := equal x (oldAt (if edit == 3 then 2 else 1))
  let arms : List Schema.SpecArm :=
    [⟨.Some (some binder),grant⟩,⟨.None,boolean (edit != 4)⟩]
  let post := clause ⟨.Match ⟨.Result,opt,span⟩ arms,.Bool,span⟩
  body "select" [opt,opt] opt (write ops 10) pre [post]

private def consumer (n edit : Nat) : Func :=
  let args := (List.range 3).map fun j => Schema.Arg.Value (.Move j)
  let call := StmtKind.Call (some 3) (.Fn 3) (if edit == 9 then args.reverse else args) []
  let step := [StmtKind.Call (some 5) (.Fn 1) [.Shared ⟨if edit == 10 then 5 else 4,[]⟩] [],
    release 4,.Let 4 (.Use (.Move 5))]
  let ops := (List.replicate n step).flatten ++ (if edit == 12 then [] else [release 4])
  let arm := write ops 50
  let pick := StmtKind.Switch (.Move 3)
    [⟨.Bind 1 [some 4],arm⟩,⟨.None,if edit == 13 then write [release 4] 100 else []⟩]
  let post := match edit with
    | 2 => boolean false
    | 14 => equal (oldAt 0) (localAt 91)
    | _ => if n == 0 then boolean true else equal (oldAt 0) (localAt 1)
  body s!"consume{n}" [opt,handle,handle] .Unit (write [call,pick,.Return none] (40+n))
    (if edit == 1 then [] else [relation]) [clause post]

private def program (ops : List Func) (edit : Nat) : Schema.Program :=
  let ops := if edit == 15 then ops.modify 1 (fun f => {f with ensures := []}) else ops
  let many := consumer 4 (if edit == 1 then 0 else edit)
  ⟨"transfer",["src/main.mkt"],[],[],[],[],ops ++
    [consumer 0 (if edit == 1 then 1 else 0),producer edit,many],[],none⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failCase "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def unresolved : Nat → List Nat
  | 1 => [0]
  | 2 => [5]
  | 3 => [2]
  | 4 => [3]
  | 5 => [0,4]
  | 6 => [1,6]
  | _ => []

private def payload :=
  [boxed 8 (number 13 .I64),boxed 27 (number 13 .I64),boxed 4 (number (-3) .I64)]

private def runCase (bs : List UInt8) (p : Schema.Program) (fid : Nat) : IO Unit := do
  let some f := p.fns[fid]? | failCase "body"
  let some j := TransferAudit.caller p iface f | failCase "call"
  unless j.caller.callee == 3 && j.output.src == 1 && j.output.draw == 2 && j.count == 3 do
    failCase "allocation provenance"
  for mask in [:8] do
    let oracle : Heap.Oracle := fun i => ((mask >>> (i-31)) % 2) == 1
    let steps := Consume.ticks j oracle 31
    let q : HostReserve.VC.Input :=
      ⟨fid,payload,⟨steps,2⟩,steps+1,31,Effects.World.finite [],Calls.noInput⟩
    let .success out := Consume.entry bs iface q oracle | failCase "consumer"
    let .success child := Export.entry bs iface (TransferAudit.childInput q j) oracle
      | failCase "producer"
    let some receipt := out.history[j.body.length]? | failCase "handoff"
    let [.pending 3 c] := receipt.mem.cells | failCase "pending destination"
    unless c.map SharedHeap.Cell.id == child.value.map SharedHeap.Cell.id &&
        c.map SharedHeap.Cell.value == child.value.map SharedHeap.Cell.value &&
        c.isSome == oracle 33 && receipt.mem.data.store.retired == child.memory.data.store.retired &&
        receipt.mem.data.stock == child.memory.data.stock do failCase "different child"
    if let some cell := c then
      unless some cell.value == payload[1]? do failCase "wrong payload owner"
    unless out.history.length == steps+1 && out.state.ticks == steps &&
        out.state.live.fid == fid && out.state.saved.isEmpty && out.memory.child.isNone &&
        out.memory.mem.cells.isEmpty && out.memory.mem.data.next == 34 &&
        out.memory.mem.data.store.retired == Export.owners c ++ child.memory.data.store.retired &&
        out.memory.mem.data.stock == child.memory.data.stock do failCase "final state"
    let mut aliases := 0
    for (s,k) in out.history.zipIdx do
      unless s.child.isSome == decide (k < j.body.length) &&
          s.mem.books.mergeSort == [4,8,27] ++ List.range' 28 q.fuel do failCase "ownership"
      if let [.active _ others cell] := s.mem.cells then
        unless some cell.id == c.map SharedHeap.Cell.id do failCase "alias identity"
        if !others.isEmpty then aliases := aliases+1
    unless aliases == (if oracle 33 && fid == 4 then 4 else 0) do failCase "clone count"
    for cut in [{q with budget := ⟨steps,1⟩},{q with budget := ⟨steps-1,2⟩},{q with fuel := steps}] do
      let .rejected .limit .. := Consume.enter p iface cut oracle | failCase "budget"

end TransferControls
open TransferControls

def main : IO Unit := do
  let some ops := [.SharedTryNew,.SharedClone].mapM (Heap.Contracts.record iface.ty iface.spelling)
    | failCase "records"
  let bs ← bytes (program ops 0)
  let some (p,t) := TransferAudit.verify bs iface 6 1 | failCase "positive"
  unless (t.functions.map fun r => (r.1,r.2.length)) == [(2,2),(3,2),(4,2)] &&
      (Discharged.published t).length == 6 && (Discharged.extra t).isEmpty do
    failCase "incomplete table"
  let sites := t.functions.flatMap fun row =>
    (row.2.filter fun g => g.cls == .precondition).map (·.site)
  unless sites == [some 40,some 44] do failCase "call sites"
  if (Consume.verify bs iface).isSome || (SharedAudit.check bs iface 6 1).isSome then
    failCase "expected extension"
  for fid in [2,4] do runCase bs p fid
  for edit in List.range' 1 15 do
    let changed ← bytes (program ops edit)
    unless (decodeAll changed).isSome do failCase s!"undecodable edit {edit}"
    if (TransferAudit.verify changed iface 6 1).isSome then failCase s!"accepted edit {edit}"
    match TransferAudit.check changed iface 6 1 with
    | some (_,audit) =>
      let all := Discharged.published audit
      let missing := (all.zipIdx.filter fun z => !(HeapAudit.discharge z.1)).map Prod.snd
      unless all.length == (if edit == 6 then 8 else 6) &&
          !missing.isEmpty && missing == unresolved edit do failCase s!"wrong goals {edit} {missing}"
    | none => unless (unresolved edit).isEmpty do failCase s!"missing questions {edit}"
  if (TransferAudit.check bs {iface with spelling := "Box<u64>"} 6 1).isSome ||
      (TransferAudit.check bs.dropLast iface 6 1).isSome ||
      (TransferAudit.check (bs ++ [0]) iface 6 1).isSome then failCase "bytes or interface"
  IO.println "Two contracted Shared consumers, one producer, six source obligations, 16 handoffs and 48 limits."
  IO.println "Six contract edits reopened the expected obligations. Nine structural edits, one spelling and two byte edits rejected."
