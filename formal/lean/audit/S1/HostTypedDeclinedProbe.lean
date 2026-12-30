import HostTypedDeclinedCheck

/-! Decode an amended Windows Codec package. A failed spawn must retire
    both nested child owners, keep every peer stack intact, and leave both
    input reads to the caller. Its recovery branch invokes Codec. -/
open Makoto.S1 Schema Cooperative Network Raw.Full Typed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Raw.Full.Value := ⟨unit,bit true,bit false⟩
private def budget : Raw.Budget := ⟨128,8⟩
private def word : Schema.Ty := .Int .U16
private def span := Span.mk 0 0 0

private def procedure (label : String) (params : Nat) (types : List Schema.Ty)
    (ret : Schema.Ty) (body : List StmtKind) (effects : List Schema.Effect) : Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let args := (List.range params).map fun k => Param.mk k .Value
  let code := body.zipIdx.map fun x => Stmt.mk x.1 x.2 span
  ⟨⟨"main",label⟩,false,false,false,false,[],args,ret,locals,
    [],[],none,[],effects,some code,none,false,span⟩

private inductive Edit where
  | valid | noAlloc | copied | reversed | overwrite | stale | leaveOwned
  deriving BEq, Repr

private def amend (p : Program) (edit : Edit) : IO Program := do
  let k := p.fns.length
  let task := Schema.Ty.Task word
  let reader := {procedure "read_byte" 0 [] Calls.byteType [] [.Io] with
    name := ⟨"@builtin","read_byte"⟩,body := none,intrinsic := some .ReadByte,
    isPublic := true,span := ⟨4294967295,0,0⟩}
  let read := fun dst => StmtKind.Call (some dst) (.Fn (k+3)) [] []
  let payload := Schema.Ty.Box (.Box word)
  let child := procedure "open" 1 [payload,.Box word,word,Calls.byteType] word
    [read 3,.Let 1 (.Unbox (.Move 0)),.Let 2 (.Unbox (.Move 1)),.Return (some (.Copy 2))] [.Io]
  let consume := {procedure "join" 1 [task] word [] [.Thread] with
    name := ⟨"@builtin","task_join"⟩,body := none,intrinsic := some (.Sync .TaskJoin),
    ensures := [⟨⟨.Bool true,.Bool,span⟩,.Intrinsic,span⟩]}
  let launched : Raw.Block := [
    ⟨.Call (some 5) (.Fn (k+1)) [.Value (.Move 3)] [],3,span⟩,
    ⟨.Drop ⟨1,[]⟩,4,span⟩,⟨.Return (some (.Copy 5)),5,span⟩]
  let unbox := if edit == .leaveOwned then Schema.Rvalue.Use (.Const (.Int "0" .U16))
    else Schema.Rvalue.Unbox (.Move (if edit == .stale then 0 else 1))
  let fallback : Raw.Block := [
    ⟨read 7,6,span⟩,⟨.Let 6 unbox,7,span⟩,
    ⟨.Call (some 8) (.Fn 10) [.Value (.Copy 6)] [],8,span⟩,
    ⟨.Return (some (.Copy 8)),9,span⟩]
  let op := if edit == .copied then Schema.Operand.Copy 2 else Schema.Operand.Move 2
  let arms : List Schema.SwitchArm := [⟨.Bind 1 [some 3],launched⟩,⟨.None,fallback⟩]
  let parent := procedure "recovery" 2
    [payload,.Box word,.Option task,task,Calls.byteType,word,word,Calls.byteType,word] word
    [.Spawn 2 k [.Move 0],if edit == .overwrite then .Let 2 .None else read 4,
      .Switch op (if edit == .reversed then arms.reverse else arms)]
    (if edit == .noAlloc then [.Thread,.Io] else [.Thread,.Alloc,.Io])
  let q := {p with fns := p.fns ++ [child,consume,parent,reader],entry := some (k+2)}
  let some (size,bits) := Windows.CoreBytes.encode 256 (Schema.encode q) | fail "encoding"
  let some r := Raw.decode ((List.range size).map fun i => (bits >>> (8*i)).toUInt8) |
    fail s!"decode {repr edit}"
  return r

private abbrev Tasks (C : Type) := Network.System C Raw.Full.Value

private def begin {C : Type} (cur : Raw.Cursor C) (p : Program) (v peers : Nat)
    (seed : Seed) : IO (Tasks C × Calls.State) := do
  let some fid := p.entry | fail "no parent"
  let some f := p.fns[fid]? | fail "parent id"
  let args := [boxed 71 (boxed 72 (number 123 .U16)),boxed 91 (number v .U16)]
  let some store := Calls.prepare p f args | fail "arguments"
  let oracle : Calls.Oracle := fun j => [some 17,some 29,none,some 41][j]?.join
  let start : Tasks C := initial cur p fid seed
  let rest := (List.range peers).map fun i => Thread.mk ({id := i+2} : Meta Raw.Full.Value) ()
  let pool := {start.pool with next := peers + 2,rest,spent := 3}
  let x : Tasks C := ⟨pool,fun i => if 1 ≤ i ∧ i < pool.next then start.stack 1 else none⟩
  return (x,Calls.boot f fid store budget oracle)

private def runOne {C : Type} (cur : Raw.Cursor C) (p : Program)
    (v peers : Nat) (seed : Seed) : IO Unit := do
  let (x,s) ← begin cur p v peers seed
  let grant := peers == 4095
  let some r := Declined.check cur p budget x s grant 1 64 | fail "recovery"
  unless r.slot == 3 && r.capture.dst == 2 && r.before.input 0 == some 29 &&
      r.before.live.store.locals[4]? == some (Calls.byteValue (some 17)) &&
      Calls.engine.gone r.before == [71,72] do fail "fork retirement or first byte"
  unless r.out.value == number v .U16 && r.out.memory.input 0 == none &&
      r.out.memory.input 1 == some 41 && r.out.memory.live.store.locals[7]? ==
      some (Calls.byteValue (some 29)) && Calls.engine.owned r.out.memory == [] &&
      Calls.engine.gone r.out.memory == [91,71,72] do fail "return, input or owners"
  let exactBudget := {budget with steps := r.out.state.ticks}
  unless (Declined.check cur p exactBudget x s grant 1 64).isSome do fail "exact budget"
  for bad in [3,4,5,r.out.state.ticks-1] do
    if (Declined.check cur p {budget with steps := bad} x s grant 1 64).isSome then
      fail "budget limit"
  if (Declined.check cur p budget x s grant 0 64).isSome ||
      (Declined.check cur p budget x s grant 2 64).isSome ||
      (Declined.check cur p budget x s grant 1 1).isSome then fail "bad prefix or fuel"
  let y := Network.run cur p exactBudget codes x (Declined.replies grant [{}] r.out)
  let .returned answer := y.pool.stop | fail "parent not returned"
  let [(1,.handle none)] := y.pool.log | fail "unexpected child"
  unless answer == r.out.value && y.pool.spent == r.out.state.ticks &&
      y.pool.next == x.pool.next && (y.stack 1).isNone && (y.stack x.pool.next).isNone &&
      (y.stack (peers+1)).isSome == (peers != 0) do fail "peer or scheduler state"
  if peers < 4095 then
    if (Declined.check cur p budget x s true 1 64).isSome then fail "granted as declined"
    let issued := tick cur p budget codes x (Fork.request true)
    let [(1,.handle (some id))] := issued.pool.log | fail "misclassified grant"
    unless id == x.pool.next && (issued.stack id).isSome do fail "missing grant"

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let file := System.FilePath.mk root / "codec.json"
  let some base := Raw.decode (← IO.FS.readBinFile file).data.toList | fail "Codec"
  let some helper := base.fns[10]? | fail "round trip"
  unless base.package == "codec" && helper.name.name == "round_trip" do fail "wrong input"
  let p ← amend base .valid
  for peers in [0,1,4094,4095] do
    for v in [0,65535] do
      for seed in [0,197] do
        runOne Raw.machine p v peers seed
        runOne Raw.source p v peers seed
  for edit in [Edit.noAlloc,.copied,.reversed,.overwrite,.stale,.leaveOwned] do
    let bad ← amend base edit
    let (x,s) ← begin Raw.machine bad 7 0 0
    let (y,t) ← begin Raw.source bad 7 0 0
    if (Declined.check Raw.machine bad budget x s false 1 64).isSome ||
        (Declined.check Raw.source bad budget y t false 1 64).isSome then fail s!"accepted {repr edit}"
  IO.println "32 refused forks on both cursors, including 8 at the task limit."
  IO.println "Checked exact time, Codec returns, both input reads and retirement of three owners."
  IO.println "Rejected six source edits, granted launches, wrong prefixes and insufficient budgets."
