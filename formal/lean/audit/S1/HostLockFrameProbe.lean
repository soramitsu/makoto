import HostLockRestores

/-! Exercise ordinary calls inside a lock on the edited Echo table. -/
open Makoto.S1 Schema Cooperative Network Registry.LockStack
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)
private def lock (i : Nat) := stmt (.WithLock none ⟨0,[]⟩ i [])

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program)
    (seed : Seed) (mode n : Nat) : IO Nat := do
  let mut x : Network.System C Nat := initial cur p 10 seed
  let b : Raw.Budget := ⟨128,if mode == 3 then n+1 else 32⟩
  let mut restored := 0
  for turn in [:80] do
    let s := x.pool
    let some q := x.stack s.current.id | fail "entry"
    unless pending q == s.locks.length do fail "frame count"
    let id := if s.locks.isEmpty then 1 else 2
    let msg : Network.Answer Nat := ⟨{},true,id,10+turn,0,Nat.add⟩
    let e := Registry.Simulation.event cur p b s msg q
    let next := tick cur p b codes x msg
    if e.status == .switched && e.mark == .ret then
      let i::tail := s.locks | fail "no held cell"
      unless s.cells i == some none && next.pool.cells i == some (some msg.value) &&
          next.pool.locks == tail do fail "restore"
      restored := restored + 1
    match next.pool.stop with
    | .live => x := next
    | .returned _ =>
      unless mode == 0 && restored == 1 && next.pool.locks.isEmpty do fail "exit"
      return restored
    | .invalid =>
      unless next.pool.locks == [1] && next.pool.cells 1 == some none &&
          ((mode == 1 && restored == 1) || (mode == 2 && restored == 0)) do fail "switch"
      return restored
    | .fault why =>
      unless mode == 3 && why == .depth && restored == 0 do fail "limit"
      return restored
    | .deadlock => fail "unexpected deadlock"
  fail "did not finish"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | fail "expected echo.json"
  let some p := Registry.check (← IO.FS.readBinFile file).data.toList 64 10 | fail "source"
  let some parent := p.fns[10]? | fail "parent"
  let some worker := p.fns[14]? | fail "worker"
  let some builtin := p.fns[0]? | fail "intrinsic"
  let mut total := 0
  for n in [:8] do
    for mode in [:4] do
      let body := [invoke 0,invoke 0,lock 14,ret]
      let mut fs := p.fns.set 10 {parent with body := some body}
      fs := fs.set 0 {builtin with intrinsic := some (.Sync .MutexNew)}
      fs := fs.set 1 {builtin with intrinsic := some (.Sync .TaskYield)}
      for i in [:n] do
        fs := fs.set (14+i) {worker with body := some [invoke (15+i),ret]}
      let inner := match mode with
        | 1 => [lock (15+n),ret]
        | 2 => [invoke 1,ret]
        | _ => [ret]
      fs := fs.set (14+n) {worker with body := some inner}
      fs := fs.set (15+n) {worker with body := some [ret]}
      let q := {p with fns := fs}
      unless Registry.checks q 64 do fail "scan"
      for k in [:4] do
        let seed := BitVec.ofNat 64 k
        total := total + (← trial Raw.machine q seed mode n) + (← trial Raw.source q seed mode n)
  IO.println s!"256 runs, {total} restored cells, 64 exits, 128 refused switches, 64 depth limits."
