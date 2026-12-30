import HostScheduleResultWindows

/-! Check each completed slot against the same two-step replay used for the
    live stacks. Force a wrong task, a wrong result and a repeated read. -/
open Makoto.S1 Schema Cooperative Network Registry.Simulation
open Tasks.Selection.Terminal (play)
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)


private def compareAt {C : Type} (s : Network.System C Nat) (t : Registry.Simulation.Table C Nat)
    (j v : Nat) : IO Unit := do
  let some (.done 0 (.inr w)) := t.tasks.read j | fail "not a finished worker"
  unless v == w do fail "different result"
  let consumed := joinOrDetach s.pool j true
  let some (who,.data z) := consumed.log.head? | fail "missing result"
  unless who == s.pool.current.id && z == v do fail "join payload"
  let dropped := joinOrDetach s.pool j false
  let some (owner,.unit) := dropped.log.head? | fail "detach"
  unless owner == who do fail "detach owner"
  for next in [consumed,dropped] do
    if (Results.valueAt next j).isSome then fail "retained after consumption"
    let .invalid := (joinOrDetach next j true).stop | fail "double join"
  if (Results.valueAt s.pool j == some (v+1)) ||
      (Results.valueAt s.pool s.pool.next).isSome then fail "wrong value or slot"

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program) (seed : Seed) : IO Nat := do
  let some entry := Raw.beginAt cur p 10 | fail "entry"
  let b : Raw.Budget := ⟨128,8⟩
  let m : Model C Nat := model cur p b
  let mut pool := first entry (V := Nat)
  let mut s : Network.System C Nat := Network.initial cur p 10 seed
  let mut completed := 0
  for k in [:48] do
    for j in [:s.pool.next] do
      if let some v := Results.valueAt s.pool j then
        compareAt s pool j v
        completed := completed + 1
    let i := s.pool.current.id
    let a : Network.Answer Nat := ⟨{condition := true},true,2,i*100+k,0,Nat.add⟩
    let data := request s.pool a
    let next := tick cur p b codes s a
    let steps : List (Tasks.Selection.Terminal.Decision (Registry.Simulation.Response Nat) Raw.Trap) :=
      [(i,.normal {answer := some (.inl data)}),(i,.normal {grant := next.pool.next != s.pool.next})]
    let some result := play m (.running pool) steps | fail "selector"
    match next.pool.stop,result with
    | .live,.running r =>
      s := next
      pool := r
    | .returned v,.exit (.inr w) =>
      unless v == w do fail "entry return"
      return completed
    | _,_ => fail "unexpected terminal"
  fail "budget"

def main (args : List String) : IO Unit := do
  let [dir] := args | fail "inputs directory"
  let some p := Registry.check (← IO.FS.readBinFile (dir ++ "/echo.json")).data.toList 64 10
    | fail "source"
  let some parent := p.fns[10]? | fail "parent"
  let some worker := p.fns[14]? | fail "worker"
  let some switcher := p.fns[0]? | fail "yield"
  let go := stmt (.Spawn 0 14 [])
  let body := [go,invoke 0,go,invoke 0,invoke 0,invoke 0,ret]
  let workers := (p.fns.set 10 {parent with body := some body}).set 14
    {worker with body := some [ret]}
  let q := {p with fns := workers.set 0 {switcher with intrinsic := some (.Sync .TaskYield)}}
  unless Registry.checks q 64 do fail "scan"
  let mut count := 0
  for k in [:16] do
    let seed := BitVec.ofNat 64 k
    let n ← trial Raw.source q seed
    unless n == (← trial Raw.machine q seed) do fail "cursor disagreement"
    count := count + 2*n
  unless count > 0 do fail "no saved results"
  IO.println s!"32 schedules, {count} saved results. Checked join, detach and repeated consumption."
