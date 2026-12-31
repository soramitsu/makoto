import HostLockTerminal

/-! Check lock ownership on both Core cursors. Edit the released
    Echo table to isolate lock recursion, absent cells and waits. -/
open Makoto.S1 Schema Cooperative Network
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)
private def msg (i : Nat) : Network.Answer Nat := ⟨{},true,i,7,8,Nat.add⟩

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program)
    (seed : Seed) (mode : Nat) : IO Unit := do
  let mut x : Network.System C Nat := initial cur p 10 seed
  for j in [:16] do
    let id := if mode == 3 then never else if mode == 4 then 25 else 1
    let out := tick cur p ⟨64,8⟩ codes x (msg id)
    let s := out.pool
    for i in [:s.newCell+2] do
      unless (s.cells i == some none) == s.locks.contains i &&
          (i < s.newCell || (s.cells i).isNone) do fail "ownership"
    unless s.locks.eraseDups == s.locks do fail "aliased"
    match s.stop with
    | .live => x := out
    | .returned _ =>
      unless s.locks.isEmpty &&
          ((mode == 0 && s.cells 1 == some (some 7)) ||
           (mode == 4 && s.now == 25) || (mode == 6 && s.cells 1 == some (some 14)))
        do fail s!"return {mode} at {j}"
      return
    | .deadlock =>
      unless (mode == 1 && s.locks == [1] && s.cells 1 == some none) ||
          (mode == 3 && s.locks.isEmpty && !s.rest.isEmpty &&
           s.rest.all (fun t => !ready t && (deadline t).isNone)) do fail s!"deadlock {mode} at {j}"
      return
    | .invalid =>
      unless (mode == 2 && s.cells 1 == none) ||
          (mode == 5 && s.locks == [1] && s.cells 1 == some none) do fail s!"invalid {mode} at {j}"
      return
    | .fault _ => fail s!"Core fault {mode} at {j}"
  fail "no terminal"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | fail "expected echo.json"
  let some p := Registry.check (← IO.FS.readBinFile file).data.toList 64 10 | fail "source"
  let some parent := p.fns[10]? | fail "parent"
  let some worker := p.fns[14]? | fail "worker"
  let some intrinsic := p.fns[0]? | fail "intrinsic"
  let lock := stmt (.WithLock none ⟨0,[]⟩ 14 [])
  for mode in [:7] do
    let op := if mode == 3 || mode == 4 then SyncOp.TaskPark else .MutexNew
    let body := match mode with
      | 2 => [lock,ret]
      | 3 | 4 => [invoke 0,ret]
      | 6 => [invoke 0,invoke 1,ret]
      | _ => [invoke 0,lock,ret]
    let nested := match mode with
      | 1 => [lock,ret]
      | 5 => [invoke 1,ret]
      | _ => [ret]
    let fns := (p.fns.set 10 {parent with body := some body}).set 14 {worker with body := some nested}
    let add := {intrinsic with intrinsic := some (.Sync .AtomicFetchAddWrap)}
    let q := {p with fns := (fns.set 0 {intrinsic with intrinsic := some (.Sync op)}).set 1 add}
    unless Registry.checks q 64 do fail "scan"
    for k in [:8] do
      let seed := BitVec.ofNat 64 k
      trial Raw.machine q seed mode
      trial Raw.source q seed mode
  IO.println "112 runs on both cursors. 48 returns, 32 deadlocks and 32 invalid operations."
