import HostScheduleReplay

/-! Feed the actual selector two decisions per cooperative tick.
    Compare the task cursor, active indices and continuations.
    The small variants isolate parking, a detached result, branching
    and an early fault. The full listener also runs at a zero budget. -/
open Makoto.S1 Schema Cooperative Network Registry.Simulation
open Tasks.Selection.Terminal (play)
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)

private def same {C : Type} (cur : Raw.Cursor C) (s : Network.System C Nat)
    (t : Registry.Simulation.Table C Nat) : IO Unit := do
  unless s.pool.next == t.tasks.next do fail "cursor"
  for i in [:s.pool.next+1] do
    match s.stack i,view (t.tasks.read i) with
    | none,none => pure ()
    | some a,some (0,⟨b,none⟩) =>
      let info := fun (x : Raw.Config C) => (x.ticks,x.live.fid,x.saved.length,
        x.live.stack.map fun
          | .block pc => ((cur.rest pc).map Stmt.site,false)
          | .loop l _ _ => ([l.site],true))
      unless info a == info b do fail "saved control"
    | _,_ => fail "liveness"

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (seed : Seed)
    (grant : Bool) (reason : Option Raw.Trap) : IO Nat := do
  let some entry := Raw.beginAt cur p 10 | fail "entry"
  let m : Model C Nat := model cur p b
  let mut pool := first entry (V := Nat)
  let mut s : Network.System C Nat := Network.initial cur p 10 seed
  for k in [:32] do
    same cur s pool
    let i := s.pool.current.id
    let arg := if i == 2 then 1 else if s.pool.spent == 1 then 2 else never
    let a : Network.Answer Nat := ⟨{condition := grant},grant,arg,i,0,Nat.add⟩
    let data := request s.pool a
    let next := tick cur p b codes s a
    let newTask := next.pool.next != s.pool.next
    let choices : List (Tasks.Selection.Terminal.Decision (Registry.Simulation.Response Nat) Raw.Trap) :=
      [(i,.normal {answer := some (.inl data)}),(i,.normal {grant := newTask})]
    if (play m (.running pool) [(i,.normal {})]).isSome ||
        (play m (.running pool) [(s.pool.next,.normal {answer := some (.inl data)})]).isSome then
      fail "missing signal or unknown task"
    let some outcome := play m (.running pool) choices | fail "selector"
    match next.pool.stop,outcome with
    | .live,.running r =>
      s := next
      pool := r
    | .returned v,.exit (.inr w) =>
      unless v == w && reason.isNone do fail "value"
      return k+1
    | .fault v,.fault w =>
      unless v == w && reason == some v do fail "fault"
      return k+1
    | _,_ => fail "unexpected terminal"
  fail "no terminal"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | fail "expected echo.json"
  let some p := Registry.check (← IO.FS.readBinFile file).data.toList 64 10 | fail "source"
  let some parent := p.fns[10]? | fail "parent"
  let some worker := p.fns[14]? | fail "worker"
  let some switcher := p.fns[0]? | fail "yield"
  let go := stmt (.Spawn 0 14 [])
  let branch := stmt (.If (.Copy 0) [invoke 0,invoke 37] [])
  let body := [go,branch,ret]
  let workers := (p.fns.set 10 {parent with body := some body}).set 14
    {worker with body := some [invoke 38,ret]}
  let q := {p with fns := workers.set 0 {switcher with intrinsic := some (.Sync .TaskYield)}}
  let detached := {q with fns := q.fns.set 10 {parent with body := some [go,invoke 36,branch,ret]}}
  unless Registry.checks q 64 && Registry.checks detached 64 do fail "scan"
  let mut count := 0
  for k in [:8] do
    let seed := BitVec.ofNat 64 k
    for (pkg,b,grant,why) in [(p,(⟨0,8⟩ : Raw.Budget),true,some Raw.Trap.steps),
        (q,⟨128,8⟩,true,none),(q,⟨128,8⟩,false,none),
        (detached,⟨128,8⟩,true,none),(q,⟨1,8⟩,true,some .steps)] do
      count := count + (← trial Raw.source pkg b seed grant why) + (← trial Raw.machine pkg b seed grant why)
  IO.println s!"80 schedules and {count} ticks. Checked {2*count} decisions and {2*count} refusals."
