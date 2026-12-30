import HostLockBase

/-! Check the oldest frame in every stored task at every live prefix.
    The unedited Echo table and scanned edits exercise both cursors. -/
open Makoto.S1 Schema Cooperative Network Registry.LockStack
set_option autoImplicit false
set_option maxRecDepth 8192

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def codes : Codes Nat := ⟨0,1,2⟩
private def stmt (kind : StmtKind) : Stmt := ⟨kind,0,⟨0,0,0⟩⟩
private def invoke (i : Nat) := stmt (.Call none (.Fn i) [] [])
private def ret := stmt (.Return none)
private def child := stmt (.Spawn 0 14 [])
private def locked := stmt (.WithLock none ⟨0,[]⟩ 15 [])

private structure Trace where
  turns : List (Nat × Raw.Status × Raw.Mark) := []
  returns : List Nat := []
  inside : Nat := 0
  restored : Nat := 0
  deriving BEq

private def exercise {C : Type} (cur : Raw.Cursor C) (p : Program) (seed : Seed)
    (mode : String) (expected : List Nat) (locks : Nat) : IO Trace := do
  let mut x : Network.System C Nat := initial cur p 10 seed
  let b : Raw.Budget := ⟨64,if mode == "fault" then 2 else 8⟩
  let mut trace : Trace := {}
  for turn in [:128] do
    let s := x.pool
    let tag := s!"{mode}/{seed.toNat}/{turn}"
    let .live := s.stop | fail s!"{tag} stopped"
    for i in [:s.next+1] do
      if let some cfg := x.stack i then
        unless !baseLock cfg && pending cfg == credit s i do fail s!"{tag} task {i}"
    let id := s.current.id
    let some q := x.stack id | fail s!"{tag} missing active frame"
    let arg := match command cur p q with
      | .sync .TaskJoin => 2
      | .sync .TaskPark => never
      | _ => 1
    let a : Network.Answer Nat := ⟨{condition := true},mode != "refused",arg,7,8,Nat.add⟩
    let e := Registry.Simulation.event cur p b s a q
    let y := tick cur p b codes x a
    trace := {trace with turns := (id,e.status,e.mark)::trace.turns}
    if e.status == .returned then
      unless q.saved.isEmpty && pending q == 0 && s.locks.isEmpty && y.pool.locks.isEmpty &&
          (y.stack id).isNone do fail s!"{tag} returning task {id}"
      for i in [:s.newCell+1] do
        unless s.cells i != some none && y.pool.cells i == s.cells i do fail s!"{tag} busy {i}"
      if let .invalid := y.pool.stop then fail s!"{tag} invalid finish"
      if mode == "ahead" && (x.stack 2).isNone then fail "no outstanding child"
      if mode == "refused" && (s.next != 2 || (x.stack 2).isSome) then fail "created child"
      if id == 2 then
        unless (x.stack 1).isSome && (y.stack 1).isSome do fail s!"{tag} lost entry"
        if mode == "both" then
          let .live := y.pool.stop | fail "worker failed to resume parent"
          unless y.pool.current.id == 1 do fail "wrong handoff"
      trace := {trace with returns := id::trace.returns}
    if e.mark == .ret && !s.locks.isEmpty then
      match e.status with
      | .running =>
        unless !q.live.unlock && y.pool.locks == [1] && y.pool.cells 1 == some none do
          fail s!"{tag} premature release"
        trace := {trace with inside := trace.inside + 1}
      | .switched =>
        unless q.live.unlock && y.pool.locks.isEmpty && y.pool.cells 1 == some (some 7) do
          fail s!"{tag} callback"
        trace := {trace with restored := trace.restored + 1}
      | _ => fail s!"{tag} unexpected lock return"
    match y.pool.stop with
    | .live => x := y; continue
    | .returned n =>
      unless mode != "fault" && mode != "parked" && mode != "absent" && id == 1 &&
          n == 7 && e.status == .returned do fail s!"{tag} entry"
    | .deadlock =>
      unless mode == "parked" && id == 2 && e.status == .returned do fail s!"{tag} parked"
    | .invalid => unless mode == "absent" do fail s!"{tag} invalid"
    | .fault why =>
      unless mode == "fault" && why == .depth && pending q == 1 && y.pool.locks == [1] &&
          y.pool.cells 1 == some none do fail s!"{tag} trapped"
    unless trace.returns.reverse == expected && trace.restored == locks && trace.inside == 2*locks do
      fail s!"{tag} returns {trace.returns.reverse}, released {trace.restored}, inner {trace.inside}"
    return trace
  fail s!"{mode} unfinished"

private def forged {C : Type} (cur : Raw.Cursor C) (p : Program) : IO Unit := do
  let q : Raw.Config C := ⟨Raw.start cur 14 [ret] true,[],0⟩
  let s : Pool Nat := {
    current := {id := 2},next := 3,newCell := 2,locks := [1],
    cells := fun i => if i == 1 then some none else none}
  let x : Network.System C Nat := ⟨s,fun i => if i == 2 then some q else none⟩
  let a : Network.Answer Nat := ⟨{},true,1,7,8,Nat.add⟩
  let e := Registry.Simulation.event cur p ⟨64,8⟩ s a q
  let y := tick cur p ⟨64,8⟩ codes x a
  unless baseLock q && pending q == 1 && e.status == .returned do fail "forged worker"
  let .invalid := y.pool.stop | fail "forged worker scheduled"

def main (args : List String) : IO Unit := do
  let [file] := args.filter (·.endsWith "echo.json") | fail "expected echo.json"
  let some p := Registry.check (← IO.FS.readBinFile file).data.toList 64 10 | fail "Echo Core"
  let some parent := p.fns[10]? | fail "entry"
  let some worker := p.fns[14]? | fail "worker"
  let some builtin := p.fns[0]? | fail "intrinsic"
  let mut fs := p.fns
  for (op,i) in [SyncOp.MutexNew,.TaskJoin,.TaskPark].zipIdx do
    fs := fs.set i {builtin with body := none,intrinsic := some (.Sync op)}
  for (body,i) in [[invoke 16,ret],[invoke 17,ret],[ret]].zipIdx do
    fs := fs.set (15+i) {worker with body := some body}
  let edit := fun (body work : Raw.Block) =>
    let table := fs.set 10 {parent with body := some body}
    {p with fns := table.set 14 {worker with body := some work}}
  for bad in [stmt (.WithLock none ⟨0,[]⟩ 0 []),stmt (.Spawn 0 fs.length [])] do
    if Registry.checks (edit [child,ret] [bad,ret]) 64 then fail "missing target"
  forged Raw.source p
  forged Raw.machine p
  let cases := [
    ("echo",p,[1],0),
    ("ahead",edit [child,ret] [ret],[1],0),
    ("refused",edit [child,ret] [ret],[1],0),
    ("parked",edit [invoke 0,child,invoke 2,ret] [locked,ret],[2],1),
    ("solo",edit [invoke 0,locked,ret] [ret],[1],1),
    ("both",edit [invoke 0,child,locked,invoke 1,ret] [locked,ret],[2,1],2),
    ("fault",edit [invoke 0,locked,ret] [ret],[],0),
    ("absent",edit [locked,ret] [ret],[],0)]
  let mut prefixes := 0
  let mut returns := 0
  let mut workers := 0
  for (mode,q,expected,locks) in cases do
    unless Registry.checks q 64 do fail s!"scan {mode}"
    for k in [0,1,17,65535] do
      let seed := BitVec.ofNat 64 k
      let a ← exercise Raw.source q seed mode expected locks
      let b ← exercise Raw.machine q seed mode expected locks
      unless a == b do fail s!"cursor mismatch {mode}/{k}"
      prefixes := prefixes + 2*a.turns.length
      returns := returns + 2*a.returns.length
      workers := workers + 2*a.returns.count 2
  IO.println s!"{prefixes} live prefixes, {returns} outer returns including {workers} worker exits."
