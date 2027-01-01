import HostScheduleModel

/-! Isolate a parent and one child. Read back the synthetic Core bytes before
    running either cursor. As in the cooperative interpreter, answers supply
    the grant, branch, join operand and return payload. -/
open Makoto.S1 Schema Cooperative Network Registry.Simulation
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def span : Span := ⟨0,0,0⟩
private def word := Schema.Ty.Int .U16
private def literal (v : Nat) := Operand.Const (.Int (toString v) .U16)
private def body (xs : List StmtKind) (start : Nat := 0) : Raw.Block :=
  xs.zipIdx.map fun x => ⟨x.1,start + x.2,span⟩
private def locals (ts : List Schema.Ty) :=
  ts.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span

private def fixture (n m v : Nat) (detach : Bool) : IO Program := do
  let task := Schema.Ty.Task word
  let wait : StmtKind := .Call (if detach then none else some 2) (.Fn 2) [.Value (.Move 1)] []
  let work (k base : Nat) := (List.range k).map fun i =>
    StmtKind.Let (base+i) (.Use (literal v))
  let yes := body (work n 3 ++ [wait,.Return (some (if detach then literal 0 else .Copy 2))]) 2
  let no := body [.Return (some (literal 0))] (4+n)
  let start := body [.Spawn 0 1 [],.Switch (.Move 0) [⟨.Bind 1 [some 1],yes⟩,⟨.None,no⟩]]
  let caller : Func := ⟨⟨"pair","parent"⟩,true,false,false,false,[],[],word,
    locals ([.Option task,task,word] ++ List.replicate n word),[],[],none,[],
    [.Thread,.Alloc],some start,none,false,span⟩
  let worker := {caller with
    name := ⟨"pair","child"⟩,locals := locals (List.replicate m word),
    effects := [],body := some (body (work m 0 ++ [.Return (some (literal v))]))}
  let join := {caller with
    name := ⟨"@builtin",if detach then "task_detach" else "task_join"⟩,
    params := [⟨0,.Value⟩],ret := if detach then .Unit else word,
    locals := locals [task],effects := [.Thread],body := none,
    intrinsic := some (.Sync (if detach then .TaskDetach else .TaskJoin))}
  let p : Program := ⟨"pair",["src/main.mkt"],[],[],[],[],[caller,worker,join],[],some 0⟩
  let some (len,bits) := Windows.CoreBytes.encode 256 (Schema.encode p) | fail "encoding"
  let bytes := (List.range len).map fun i => (bits >>> (8*i)).toUInt8
  let some q := Registry.check bytes 64 0 | fail "entry"
  return q

private def reply (grant := true) (target := 2) (value := 0) : Network.Answer Nat :=
  ⟨{arm := if grant then 0 else 1},grant,target,value,0,Nat.add⟩

private def localSteps {C : Type} (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (s : Network.System C Nat) (count owner : Nat) : IO (Network.System C Nat) := do
  let mut x := s
  for _ in [:count] do
    let .live := x.pool.stop | fail "early stop"
    unless x.pool.current.id == owner do fail "early switch"
    let some cfg := x.stack owner | fail "local stack"
    let .ordinary := command cur p cfg | fail "unexpected instruction"
    let .running := (event cur p b x.pool (reply true) cfg).status | fail "local event"
    x := tick cur p b codes x (reply true)
  return x

private def trial {C : Type} (cur : Raw.Cursor C) (p edited : Program) (seed : Seed)
    (n m v : Nat) : IO Unit := do
  let b : Raw.Budget := ⟨n+m+5,8⟩
  let start : Network.System C Nat := Network.initial cur p 0 seed
  let go := reply true
  let some entry := start.stack 1 | fail "missing caller"
  let .spawn 1 := command cur p entry | fail "spawn target"
  let after := tick cur p b codes start go
  let [(1,.handle (some 2))] := after.pool.log | fail "spawn receipt"
  let caller ← localSteps cur p b after (n+1) 1
  let some frame := caller.stack 1 | fail "missing parent continuation"
  let .sync .TaskJoin := command cur p frame | fail "join instruction"
  let wait := event cur p b caller.pool go frame
  unless wait.status == .switched && wait.mark == .yield do fail "join switch"
  let child := tick cur p b codes caller go
  let some worker := child.stack 2 | fail "missing worker"
  unless worker.live.fid == 1 && worker.ticks == 0 do fail "worker entry"
  let endWork ← localSteps cur p b child m 2
  let [j] := endWork.pool.rest | fail "single waiter"
  unless j.status.id == 1 && j.status.wait == .join 2 &&
      j.status.wake.isNone && j.status.result.isNone && endWork.pool.current.id == 2 do
    fail "lost join"
  let some job := endWork.stack 2 | fail "worker continuation"
  let out := reply true 2 v
  let .returned := (event cur p b endWork.pool out job).status | fail "worker return"
  let answers := List.replicate (n+3+m) go ++ [out]
  let wake := Network.run cur p b codes start answers
  let .live := wake.pool.stop | fail "no wake"
  let [(1,.data got),(1,.handle (some 2))] := wake.pool.log | fail "receipt order"
  unless got == v && wake.pool.current.id == 1 && wake.pool.current.wait == .ready &&
      wake.pool.current.wake.isNone && wake.pool.rest.isEmpty && (wake.stack 2).isNone &&
      (wake.stack 1).isSome && wake.pool.spent == n+m+4 do fail "wrong recipient or payload"
  let .returned value := (tick cur p b codes wake out).pool.stop | fail "resumed caller"
  unless value == v do fail "caller result"

  let wrong := tick cur p b codes caller (reply true 3)
  let .invalid := wrong.pool.stop | fail "unknown handle accepted"
  let denied := Network.run cur p b codes start [reply false,reply false,go]
  let .returned 0 := denied.pool.stop | fail "missing refusal"
  let [(1,.handle none)] := denied.pool.log | fail "refusal receipt"
  unless denied.pool.next == 2 && (denied.stack 2).isNone do fail "refused worker installed"
  let changed := Network.run cur edited b codes (Network.initial cur edited 0 seed)
    (List.replicate (n+3) go)
  let [(1,.unit),(1,.handle (some 2))] := changed.pool.log | fail "detach receipt"
  let [orphan] := changed.pool.rest | fail "detached child"
  unless changed.pool.current.id == 1 && orphan.status.id == 2 && orphan.status.detached do
    fail "detach blocked"
  let short := Network.run cur p {b with steps := n+m+3} codes start answers
  let .fault .steps := short.pool.stop | fail "return past budget"
  let [(1,.handle (some 2))] := short.pool.log | fail "fault delivered a result"

def main : IO Unit := do
  let mut count := 0
  for (n,m,v) in [(0,0,0),(1,2,37),(4,9,65535),(7,1,42)] do
    let p ← fixture n m v false
    let edited ← fixture n m v true
    for k in [0,1,2,18446744073709551615] do
      let seed := BitVec.ofNat 64 k
      trial Raw.source p edited seed n m v
      trial Raw.machine p edited seed n m v
      count := count + 2
  IO.println s!"{count} decoded spawn, blocking join and return runs with exact wake logs."
  IO.println s!"{4*count} wrong handle, refusal, detach and return budget controls."
