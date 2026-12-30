import HostReapWindows

open Makoto.S1 Schema Cooperative Network Registry.Simulation
open Tasks.Selection.Terminal (play)
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)

open Registry.Simulation.Results.Reaping
private abbrev PickStep := Tasks.Selection.Terminal.Decision (Registry.Simulation.Response Nat) Raw.Trap

private def checkSlots {C : Type} (s : Network.System C Nat)
    (t : Registry.Simulation.Table C Nat) : IO Unit := do
  unless s.pool.next == t.tasks.next do fail "next"
  for j in [:s.pool.next + 1] do
    match t.tasks.read j, s.stack j, Results.valueAt s.pool j with
    | some (.live 0 ⟨_,none⟩),some _,none => pure ()
    | some (.done 0 (.inr v)),none,some w => unless v == w do fail "payload"
    | none,none,none => pure ()
    | _,_,_ => fail "task shape"

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program) (seed : Seed)
    (n : Nat) : IO (Nat × Nat) := do
  let some entry := Raw.beginAt cur p 10 | fail "entry"
  let b : Raw.Budget := ⟨4096,8⟩
  let m : Model C Nat := machine cur p b
  let mut pool := first entry (V := Nat)
  let mut s : Network.System C Nat := Network.initial cur p 10 seed
  let mut target := n+1
  let mut collected := 0
  let mut kept := 0
  for _ in [:16*n+24] do
    checkSlots s pool
    let i := s.pool.current.id
    let some cfg := s.stack i | fail "current"
    let a : Network.Answer Nat := ⟨{},true,target,i,0,Nat.add⟩
    if let .sync op := command cur p cfg then
      if op == .TaskJoin || op == .TaskDetach then target := target - 1
    let data := execute (request s.pool a)
    let next := tick cur p b codes s a
    let steps : List PickStep :=
      [(i,.normal {answer := some (.inl data)}),(i,.normal {grant := next.pool.next != s.pool.next})]
    let some result := play m (.running pool) steps | fail "selector"
    match next.pool.stop,result with
    | .live,.running r =>
      s := next
      pool := r
      let current := s.pool.current.id
      for j in [:s.pool.next] do
        if let some (.done 0 (.inr v)) := pool.tasks.read j then
          unless j == v do fail "wrong worker"
          if (Results.valueAt s.pool j).isSome then
            kept := kept + 1
          else
            let join : List PickStep :=
              [(current,.normal {answer := some (.inl (collect j v))}),(current,.normal {})]
            let some (.running cleaned) := play m (.running pool) join | fail "reap"
            unless (cleaned.tasks.read j).isNone && (play m (.running cleaned) join).isNone do
              fail "duplicate consumption"
            pool := cleaned
            collected := collected + 1
    | .returned 1,.exit (.inr 1) => return (collected,kept)
    | _,_ => fail "unexpected terminal"
  fail "budget"

def main (args : List String) : IO Unit := do
  let [dir] := args | fail "inputs directory"
  let some p := Registry.check (← IO.FS.readBinFile (dir ++ "/echo.json")).data.toList 64 10
    | fail "source"
  let some parent := p.fns[10]? | fail "parent"
  let some worker := p.fns[14]? | fail "worker"
  let some join := p.fns[35]? | fail "join"
  let some switcher := p.fns[0]? | fail "yield"
  let mut releases := 0
  let mut observations := 0
  for op in [SyncOp.TaskJoin,SyncOp.TaskDetach] do
    for n in [1,2,7,11] do
      let pause := if op == .TaskDetach then [invoke 0] else []
      let body := List.replicate n (stmt (.Spawn 0 14 [])) ++ pause ++
        List.replicate n (invoke 35) ++ pause ++ [ret]
      let fs := (p.fns.set 10 {parent with body := some body}).set 14 {worker with body := some [ret]}
      let calls := fs.set 35 {join with intrinsic := some (.Sync op)}
      let q := {p with fns := calls.set 0 {switcher with intrinsic := some (.Sync .TaskYield)}}
      unless Registry.checks q 64 do fail "scan"
      for k in [:16] do
        let seed := BitVec.ofNat 64 k
        let counts ← trial Raw.source q seed n
        unless counts == (← trial Raw.machine q seed n) do fail "cursor disagreement"
        if op == .TaskJoin && counts.1 != n then fail "unreaped join"
        releases := releases + 2*counts.1
        observations := observations + 2*counts.2
  unless releases > 672 && observations > 0 do fail s!"missing route {releases} {observations}"
  IO.println s!"256 schedules, {releases} reaped results and repeat refusals, {observations} retained observations."
