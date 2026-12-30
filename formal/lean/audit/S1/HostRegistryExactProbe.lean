import HostRegistryExact

/-! Spawn a fan-out of children and collect them in reverse order.
    Test stack reclamation before and after queued results are joined.
    Dynamic operands are modeled by answers to the control interpreter. -/
open Makoto.S1 Schema Cooperative Network
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def call (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)

private def slots {C : Type} (s : Network.System C Nat) : Bool :=
  let tasks := Registry.full s.pool
  let keys := ids tasks
  let pending := ids (tasks.filter (fun t => t.status.result.isNone))
  keys.eraseDups == keys && keys.all (fun i => 0 < i && i < s.pool.next) &&
    (List.range (s.pool.next+1)).all (fun i => (s.stack i).isSome == pending.contains i)

private def trial {C : Type} (cur : Raw.Cursor C) (p : Program) (n : Nat)
    (seed : Seed) : IO Nat := do
  let mut s : Network.System C Nat := Network.initial cur p 10 seed
  let ghost := {s with stack := fun i => if i == 2 then s.stack 1 else s.stack i}
  if slots ghost || slots (C := C) {s with stack := fun _ => none} ||
      slots {s with pool := save s.pool s.pool.current} then fail "inventory control"
  let mut target := n+1
  let mut finished := 0
  for _ in [:8*n+12] do
    match s.pool.stop with
    | .live =>
      unless slots s do fail "wrong registry"
      let i := s.pool.current.id
      let some cfg := s.stack i | fail "missing active"
      let a : Network.Answer Nat := ⟨{},true,target,i,0,Nat.add⟩
      if let .sync .TaskJoin := command cur p cfg then target := target-1
      if i != 1 then finished := finished+1
      s := tick cur p ⟨4096,8⟩ codes s a
    | .returned 1 =>
      let values := s.pool.log.filterMap fun
        | (1,.data v) => some v
        | _ => none
      unless target == 1 && values == List.range' 2 n && finished == n && s.pool.next == n+2 do
        fail "lost or duplicate worker"
      return finished
    | _ => fail "terminal"
  fail "timeout"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | fail "expected Echo"
  let some p := Registry.check (← IO.FS.readBinFile file).data.toList 64 10 | fail "Core"
  let some parent := p.fns[10]? | fail "parent"
  let some worker := p.fns[14]? | fail "worker"
  let some join := p.fns[35]? | fail "join"
  let some switcher := p.fns[0]? | fail "yield"
  let mut total := 0
  for n in [1,2,7,23] do
    let body := List.replicate n (stmt (.Spawn 0 14 [])) ++ [call 0] ++
      List.replicate n (call 35) ++ [ret]
    let fs := (p.fns.set 10 {parent with body := some body}).set 14 {worker with body := some [ret]}
    let gs := fs.set 0 {switcher with intrinsic := some (.Sync .TaskYield)}
    let q := {p with fns := gs.set 35 {join with intrinsic := some (.Sync .TaskJoin)}}
    unless Registry.checks q 64 do fail "scan"
    for k in [:8] do
      let seed := BitVec.ofNat 64 k
      total := total + (← trial Raw.machine q n seed) + (← trial Raw.source q n seed)
  IO.println s!"64 schedules, {total} worker returns and 192 malformed inventories checked."
