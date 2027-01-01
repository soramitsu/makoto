import HostScheduleResultWindowsTransfer

open Makoto.S1 Schema Cooperative Network Registry.Simulation
open Tasks.Selection.Terminal (play)
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program) (seed : Seed)
    (n : Nat) : IO (Nat × Nat × Nat) := do
  let some entry := Raw.beginAt cur p 10 | fail "entry"
  let b : Raw.Budget := ⟨4096,8⟩
  let m : Model C Nat := model cur p b
  let mut pool := first entry (V := Nat)
  let mut s : Network.System C Nat := Network.initial cur p 10 seed
  let mut target := n+1
  let mut immediate := 0
  let mut delayed := 0
  let mut held := 0
  let mut deliveredLater := 0
  for _ in [:12*n+24] do
    let i := s.pool.current.id
    let some cfg := s.stack i | fail "current"
    let a : Network.Answer Nat := ⟨{},true,target,i,0,Nat.add⟩
    if let .sync .TaskJoin := command cur p cfg then
      if let some value := Results.valueAt s.pool target then
        unless value == target do fail "held payload"
        held := held + 1
      target := target-1
    let data := request s.pool a
    let next := tick cur p b codes s a
    let steps : List (Tasks.Selection.Terminal.Decision (Registry.Simulation.Response Nat) Raw.Trap) :=
      [(i,.normal {answer := some (.inl data)}),(i,.normal {grant := next.pool.next != s.pool.next})]
    let some result := play m (.running pool) steps | fail "selector"
    match next.pool.stop,result with
    | .live,.running r =>
      for waiter in s.pool.rest do
        if let some value := waiter.status.wake then
          let j := waiter.status.id
          unless j != i && waiter.status.wait == .ready && waiter.status.result.isNone do
            fail "invalid pending result"
          if next.pool.current.id == j then
            let some (who,.data reply) := next.pool.log.head? | fail "delayed response"
            unless who == j && reply == value && next.pool.current.wake.isNone do
              fail "wrong delayed response"
            deliveredLater := deliveredLater + 1
          else
            let some z := next.pool.rest.find? (fun t => t.status.id == j)
              | fail "pending result lost"
            unless z.status.wait == .ready && z.status.wake == some value && z.status.result.isNone do
              fail "pending result changed"
      if let .returned := (event cur p b s.pool a cfg).status then
        let some (.done 0 (.inr value)) := r.tasks.read i | fail "result table"
        unless value == i && (next.stack i).isNone do fail "retirement"
        if let some j := Results.waitingFor s.pool then
          unless j.status.wake.isNone && j.status.result.isNone && (next.stack j.status.id).isSome do fail "lost waiter"
          if next.pool.current.id == j.status.id then
            let some (who,.data delivered) := next.pool.log.head? | fail "delivery"
            unless who == j.status.id && delivered == value && next.pool.current.wake.isNone do
              fail "wrong immediate response"
            immediate := immediate + 1
          else
            let some z := next.pool.rest.find? (fun t => t.status.id == j.status.id)
              | fail "missing wake"
            unless z.status.wait == .ready && z.status.wake == some value do fail "wrong wake"
            delayed := delayed + 1
      s := next
      pool := r
    | .returned 1,.exit (.inr 1) =>
      let values := next.pool.log.filterMap fun
        | (1,.data v) => some v
        | _ => none
      unless values == (List.range n).map (·+2) &&
          deliveredLater == delayed && immediate + delayed + held == n do fail "delivery order or multiplicity"
      return (immediate,delayed,held)
    | _,_ => fail "unexpected terminal"
  fail "budget"

def main (args : List String) : IO Unit := do
  let [dir] := args | fail "inputs directory"
  let some p := Registry.check (← IO.FS.readBinFile (dir ++ "/echo.json")).data.toList 64 10
    | fail "source"
  let some parent := p.fns[10]? | fail "parent"
  let some worker := p.fns[14]? | fail "worker"
  let some join := p.fns[35]? | fail "join"
  let mut now := 0
  let mut later := 0
  let mut stored := 0
  for n in [1,2,7,11] do
    let body := List.replicate n (stmt (.Spawn 0 14 [])) ++ List.replicate n (invoke 35) ++ [ret]
    let fs := (p.fns.set 10 {parent with body := some body}).set 14 {worker with body := some [ret]}
    let q := {p with fns := fs.set 35 {join with intrinsic := some (.Sync .TaskJoin)}}
    unless Registry.checks q 64 do fail "scan"
    for k in [:16] do
      let seed := BitVec.ofNat 64 k
      let counts ← trial Raw.source q seed n
      unless counts == (← trial Raw.machine q seed n) do fail "cursor disagreement"
      now := now + 2*counts.1
      later := later + 2*counts.2.1
      stored := stored + 2*counts.2.2
  unless now > 0 && later > 0 && stored > 0 do fail "missing return route"
  IO.println s!"128 schedules, {now} immediate wakes, {later} queued wakes delivered, {stored} stored results."
