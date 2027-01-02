import WindowsPausesReplay
import WindowsPausesRunsExact

/-! Exercise every worker position between yields and the join.
    A separate fixture reads a second byte only after refusal and EOF. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def q : Fork.Invocation.Request :=
  ⟨64,⟨256,8⟩,[],fun i => [37,41,42][i]?,⟨0,0,0,16,16⟩,⟨unit,bit true,bit false⟩,128,16⟩
private def span := Span.mk 0 0 0
private def word : Schema.Ty := .Int .U8
private def zero : Schema.Operand := .Const (.Int "0" .U8)
private def make (label : String) (types : List Schema.Ty) (ret : Schema.Ty)
    (effects : List Schema.Effect) (body : Option Raw.Block) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"main",label⟩,false,false,false,false,[],[],ret,locals,[],[],none,[],effects,body,none,false,span⟩

private def read (dst site : Nat) : Stmt := ⟨.Call (some dst) (.Fn 1) [] [],site,span⟩
private def ret (x : Schema.Operand) (site : Nat) : Stmt := ⟨.Return (some x),site,span⟩
private def sample (site slot : Nat) : Raw.Block :=
  [read slot site,⟨.Switch (.Copy slot)
    [⟨.Some (some (slot+1)),[ret (.Copy (slot+1)) (site+2)]⟩,
     ⟨.None,[ret zero (site+3)]⟩],site+1,span⟩]

private inductive Edit where
  | clean | argument | wrongOp | copyJoin | adaptive
  deriving BEq

private def clause (op : SpecBinOp) (n : Nat) : Clause :=
  let check := SpecKind.Binary op ⟨.Result,word,span⟩ ⟨.Int (toString n),word,span⟩
  ⟨⟨check,.Bool,span⟩,.Inline,span⟩

private def fixture (k : Nat) (edit : Edit := .clean) (avoid : Option Nat := some 255) :
    IO (List UInt8) := do
  let reader := {make "read_byte" [] Calls.byteType [.Io] none with
    name := ⟨"@builtin","read_byte"⟩,isPublic := true,intrinsic := some .ReadByte,
    span := ⟨4294967295,0,0⟩}
  let worker := make "worker" [Calls.byteType,word] word [.Io] (some (sample 0 0))
  let task := Schema.Ty.Task word
  let joinFn := {make "join" [task] word [.Thread] none with
    name := ⟨"@builtin","task_join"⟩,params := [⟨0,.Value⟩],intrinsic := some (.Sync .TaskJoin)}
  let op := if edit == .wrongOp then SyncOp.TaskPark else .TaskYield
  let pause := {make "yield" [] .Unit [.Thread] none with
    name := ⟨"@builtin","task_yield"⟩,intrinsic := some (.Sync op)}
  let yields : Raw.Block := (List.range k).map fun i =>
    let args := if edit == .argument && i == k/2 then [Schema.Arg.Value zero] else []
    ⟨.Call none (.Fn 3) args [],i+2,span⟩
  let handle := if edit == .copyJoin then Schema.Operand.Copy 1 else .Move 1
  let finish := if edit == .adaptive then [ret zero (k+3)] else sample (k+3) 3
  let good := yields ++ [⟨.Call (some 2) (.Fn 2) [.Value handle] [],k+2,span⟩] ++ finish
  let bad : Raw.Block := if edit == .adaptive then
    [read 3 (k+7),⟨.Switch (.Copy 3)
      [⟨.Some (some 4),[ret zero (k+9)]⟩,⟨.None,sample (k+10) 5⟩],k+8,span⟩]
    else sample (k+7) 3
  let body : Raw.Block := [⟨.Spawn 0 0 [],0,span⟩,
    ⟨.Switch (.Move 0) [⟨.Bind 1 [some 1],good⟩,⟨.None,bad⟩],1,span⟩]
  let last := (avoid.map (clause .Ne)).getD (clause .Ge 0)
  let parent := {make "read" [.Option task,task,word,Calls.byteType,word,Calls.byteType,word]
    word [.Thread,.Alloc,.Io] (some body) with ensures := [clause .Le 255,last]}
  let p : Program := ⟨"pauses",["src/main.mkt"],[],[],[],[],
    [worker,reader,joinFn,pause,parent],[],some 4⟩
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode p) | fail "encoding"
  return (List.range size).map fun i => (bits >>> (8*i)).toUInt8

private def order (k j : Nat) : List Nat :=
  List.replicate (j+3) 1 ++ [2,2,2] ++ List.replicate (k-j+3) 1

private def delivered (k : Nat) (a : Fork.Invocation.Report)
    {C : Type} (z : Draws.Leaf C Raw.Full.Value) : Bool :=
  let s := z.state
  s.pool.rest.isEmpty && (s.stack 1).isNone && (s.stack 2).isNone &&
    s.pool.spent == z.order.length && Fork.Invocation.spent (z.rest 1) &&
    match z.bits,s.pool.stop,s.pool.log with
    | [true],.returned v,(1,.data w)::rest =>
      match rest.reverse with
      | (1,.handle (some 2))::units =>
        units.length == k && units.all (fun u => match u with | (1,.unit) => true | _ => false) &&
        s.pool.next == 3 && v == a.yes.parent.value && w == a.yes.worker.value &&
        s.pool.spent == a.yes.parent.state.ticks && Fork.Invocation.spent (z.rest 2)
      | _ => false
    | [false],.returned v,[(1,.handle none)] =>
      s.pool.next == 2 && v == a.no.out.value && s.pool.spent == a.no.out.state.ticks &&
      z.order == [1,1,1,1,1] && !Fork.Invocation.spent (z.rest 2)
    | _,_,_ => false

private def trial (k : Nat) (req : Fork.Invocation.Request) : IO Unit := do
  let bs ← fixture k
  let some a := Fork.Pauses.translate k bs req | fail s!"translate {k}"
  let grant := a.leaves.filter fun z => z.bits == [true]
  let byte (i : Nat) := number ((req.input i).getD 0).toNat .U8
  let site (i n : Nat) := some (if (req.input i).isSome then n else n+1)
  unless a.entry == 4 && a.yes.worker.value == byte 0 && a.yes.parent.value == byte 1 &&
      a.no.out.value == byte 0 && a.yes.worker.memory.input 0 == req.input 1 &&
      a.no.out.memory.input 0 == req.input 1 && a.yes.parent.memory.input 0 == req.input 2 &&
      a.grant.map (·.site) == List.replicate 2 (site 1 (k+5)) &&
      a.refusal.map (·.site) == List.replicate 2 (site 0 (k+9)) do fail "wrong read or return"
  unless a.leaves.length == k+2 && grant.length == k+1 && a.leaves.all (delivered k a) &&
      (List.range (k+1)).all (fun j => grant.any fun z => z.order == order k j) do
    fail s!"wrong order or delivery for {k} yields"
  if k == 2 then
    let check := Fork.Pauses.exactOrders k bs req
    unless (check [0,2,6]).isSome do fail "missing concrete order"
    for seeds in [[],[0,2],[0,2,2]] do
      if (check seeds).isSome then fail "incomplete seed set"
  let data := Fork.Pauses.script k a.yes a.no
  for offset in [1,2] do
    let play := fun {C : Type} (cur : Raw.Cursor C) =>
      Draws.play cur a.core req.budget req.codes req.fuel data
        (Network.initial cur a.core a.entry 17) (· == 1) offset
    let some m := play Raw.machine | fail "machine playback"
    let some s := play Raw.source | fail "source playback"
    unless delivered k a m && delivered k a s && m.bits == [offset == 1] && m.bits == s.bits &&
        m.order == s.order && a.leaves.any (fun z => z.order == m.order && z.bits == m.bits) do
      fail "playback outside the explored orders"
  let replay := Fork.Pauses.verify k bs req
  unless (replay a.grant a.refusal).isSome do fail "replay"
  if (replay a.grant.reverse a.refusal).isSome || (replay a.grant a.refusal.dropLast).isSome ||
      (replay a.refusal a.grant).isSome then fail "altered transcript"

private def controls (k : Nat) : IO Unit := do
  let bs ← fixture k
  let some a := Fork.Pauses.translate k bs q | fail "control baseline"
  for edit in [Edit.argument,.wrongOp,.copyJoin] do
    let bs ← fixture k edit
    unless (Fork.Invocation.verifyTable bs).isSome && (Registry.check bs q.depth 4).isSome do
      fail "malformed fixture table"
    if (Fork.Pauses.translate k bs q).isSome then fail "malformed yield or join"
  for avoid in [37,41] do
    let bs ← fixture k .clean (some avoid)
    let some bad := Fork.Pauses.translate k bs q | fail "false claim not generated"
    let holds (out : Calls.Good) :=
      Fork.Post.clauses bad.core bad.no.caller [] out.memory.live.store out.value
    unless holds bad.yes.parent == (avoid == 37) && holds bad.no.out == (avoid == 41) do
      fail "wrong failing path"
    if (Fork.Pauses.verify k bs q bad.grant bad.refusal).isSome then fail "false claim accepted"
  let tight := {q with budget := ⟨k+9,8⟩,fuel := k+9,sizes := ⟨0,0,0,3,3⟩,deniedFuel := 3}
  unless (Fork.Pauses.verify k bs tight a.grant a.refusal).isSome do fail "exact budget"
  for req in [{tight with fuel := k+8},{tight with budget := ⟨k+8,8⟩},
      {tight with deniedFuel := 2},{tight with sizes := ⟨0,0,0,2,3⟩},
      {tight with sizes := ⟨0,0,0,3,2⟩}] do
    if (Fork.Pauses.translate k bs req).isSome then fail "short budget"
  let altered := {q with input := fun i => [37,12,42][i]?}
  unless (Fork.Pauses.translate k bs altered).isSome do fail "changed input"
  if (Fork.Pauses.verify k bs altered a.grant a.refusal).isSome then fail "stale input"
  if (Fork.Pauses.translate (k+1) bs q).isSome || (Fork.Pauses.translate (k-1) bs q).isSome then
    fail "wrong yield count"

private def keys : List (List (Option UInt8)) :=
  let bytes := (List.range 256).map (some ∘ Nat.toUInt8)
  ((none::bytes).map fun b => [none,b]) ++ bytes.map fun b => [b]

private def adaptive (valid : Bool) : IO Unit := do
  let k := 2
  let bs ← fixture k .adaptive (if valid then none else some 255)
  let some d := Fork.Domain.prepare bs q.depth 1 | fail "adaptive plan"
  let some [rows] := Fork.Pauses.record k d q 515 | fail "adaptive table"
  unless rows.length == 513 && rows.map Prod.fst == keys do fail "prefix order"
  for (x,e) in rows do
    let req := {q with input := fun i => if i < x.length then x[i]?.join else some 82}
    let some a := Fork.Pauses.row k d req | fail "suffix replay"
    let byte (i : Nat) := number ((req.input i).getD 0).toNat .U8
    let expected : Fork.Domain.Evidence := ⟨[],a.grant,a.refusal⟩
    unless e == expected && a.yes.worker.value == byte 0 && a.yes.parent.value == number 0 .U8 &&
        a.yes.worker.memory.input 0 == req.input 1 && a.yes.parent.memory.input 0 == req.input 1 &&
        a.no.out.memory.input 0 == some 82 &&
        a.no.out.value == (if x.length == 2 then byte 1 else number 0 .U8) &&
        Fork.Invocation.accepts req a == (valid || x != [none,some 255]) do fail "prefix meaning"
  let replay := Fork.Pauses.replay k bs q 1 515
  unless (replay [rows]).isSome == valid do fail "prefix validity"
  if !valid then return
  let alt := {q with input := fun _ => some 99}
  unless (Fork.Pauses.replay k bs alt 1 515 [rows]).isSome do fail "default stream"
  if (Fork.Pauses.record k d q 514).isSome || (Fork.Pauses.replay k bs q 1 514 [rows]).isSome ||
      (Fork.Pauses.replay 1 bs q 1 515 [rows]).isSome then fail "work cap or wrong yield count"
  let a::b::tail := rows | fail "first two prefixes"
  for edit in [rows.dropLast,b::a::tail,([none],a.2)::b::tail,
      (a.1,{a.2 with refusal := []})::b::tail] do
    if (replay [edit]).isSome then fail "altered prefix or evidence"

def main : IO Unit := do
  for k in [0,1,2,5,12] do trial k q
  trial 0 {q with input := fun i => [none,some 41,some 42][i]?.join}
  trial 2 {q with input := fun i => [some 37,none,some 42][i]?.join}
  controls 5
  adaptive true
  adaptive false
  IO.println "Checked 0, 1, 2, 5 and 12 yields, every worker position and both allocation outcomes."
  IO.println "Replayed both cursors and EOF. Rejected wrong counts, malformed calls and short budgets."
  IO.println "Rejected stale or altered evidence and a false contract on each branch."
  IO.println "Verified 513 input prefixes in 515 probes. Rejected 514 and a false claim after EOF."
  IO.println "Witnessed all four orders at two yields with seeds 0, 2 and 6. Rejected incomplete sets."
