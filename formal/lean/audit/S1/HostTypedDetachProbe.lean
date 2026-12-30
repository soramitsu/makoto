import HostTypedDetachBytes

/-! The unmodified Echo parent runs through both scheduler cursors.
    Check the actual grant against the address-free handle, including
    the blocked conversion and consumption at the detach instruction. -/
open Makoto.S1 Schema HostLive.StaticFlow.CellStep Mutex Mutex.Accept
open Cooperative Network Typed.Detach
open HostReserve.VC.Package.Echo.Parent (grant root)
open Raw.Full (number unit bit)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private abbrev V := Raw.Full.Value
private def codes : Codes V := ⟨number 0 .I64,bit true,bit false⟩
private def seed : Seed := 197
private def history : List (Nat × Network.Reply V) := [(1,.id 2),(1,.id 1)]

private def checkCells (s : Network.Pool V) : IO Unit := do
  unless s.locks.isEmpty && s.newCell == 3 && s.cells 1 == some (some (EchoLock.stats 0 0)) &&
      s.cells 2 == some (some (EchoCounter.word 0)) && (s.cells 3).isNone do fail "registry"
  let some (mu,held) := Cells.lock s.cells 1 | fail "mutex not available"
  unless mu == EchoLock.stats 0 0 && (Cells.lock held 1).isNone && (Cells.take held 1).isNone &&
      held 2 == s.cells 2 do fail "mutex exclusion"
  let next := EchoLock.stats 9 5
  let some restored := Cells.unlock held 1 next | fail "unlock"
  unless restored 1 == some (some next) && restored 2 == s.cells 2 &&
      (Cells.unlock restored 1 next).isNone do fail "unlock ownership"

private def live {C : Type} (cur : Raw.Cursor C) (s : System C V)
    (ticks pc : Nat) (m : Mode) : IO Unit := do
  let .live := s.pool.stop | fail "inactive parent"
  let some q := s.stack 1 | fail "missing main"
  unless q.ticks == ticks && s.pool.spent == ticks && q.live.fid == 10 &&
      Raw.Full.place cur q.live.stack == pc && s.pool.current.id == 1 &&
      s.pool.now == 123 && s.pool.seed == seed && (s.stack 3).isNone do
    fail s!"parent state at {ticks}/{pc}"
  match m,s.pool.log with
  | .start,[(1,.id 2),(1,.id 1)] => pure ()
  | .denied,[(1,.handle none),(1,.id 2),(1,.id 1)] => pure ()
  | .pending,[(1,.handle (some 2)),(1,.id 2),(1,.id 1)] => pure ()
  | .detached,[(1,.unit),(1,.handle (some 2)),(1,.id 2),(1,.id 1)] => pure ()
  | _,_ => fail "wrong handle history"
  if m.child then
    let [entry] := s.pool.rest | fail "one queued child"
    let some child := s.stack 2 | fail "no child stack"
    unless entry.status.id == 2 && entry.status.wait == .ready && entry.status.result.isNone &&
        entry.status.detached == (m == .detached) && s.pool.next == 3 &&
        child.live.fid == 14 && child.ticks == 0 && child.saved.isEmpty do fail "changed child"
  else
    unless s.pool.rest.isEmpty && (s.stack 2).isNone && s.pool.next == 2 do fail "invented child"
  checkCells s.pool

private def runBranch {C : Type} (cur : Raw.Cursor C) (p : Program)
    (start : System C V) (yes : Bool) : IO Unit := do
  let run := Network.run cur p root.budget codes
  let j := Post.selected yes
  let before := launchAnswers unit yes
  live cur start 57 50 .start
  let cloned := run start (before.take 4)
  live cur cloned 61 54 .start
  let some q := cloned.stack 1 | fail "caller"
  let .spawn 14 := command cur p q | fail "spawn target"
  let issued := run start before
  live cur issued 62 55 (result yes)
  let mid := run issued (afterAnswers unit j (Post.before j))
  live cur mid 64 (if yes then 59 else 58) (result yes)
  let later := afterAnswers unit j (Post.later j)
  for k in [64,65] do
    let halted := Network.run cur p {root.budget with steps := k} codes mid later
    let .fault .steps := halted.pool.stop | fail "missed exhaustion"
    unless halted.pool.spent == k+1 && halted.pool.next == mid.pool.next &&
        halted.pool.log.length == mid.pool.log.length do fail "short-budget effect"
    checkCells halted.pool
  let extend := Network.run cur p Post.longer codes
  if yes then
    let about := extend mid (later.take 1)
    live cur about 65 60 .pending
    let some atDetach := about.stack 1 | fail "parent before detach"
    let .sync .TaskDetach := command cur p atDetach | fail "detach opcode"
    for wrong in [0,1,3] do
      let bad := Network.tick cur p Post.longer codes about (response unit {} false wrong)
      let .invalid := bad.pool.stop | fail "wrong task id accepted"
  let final := extend mid later
  live cur final 66 (if yes then 32 else 61) (released yes)

private def frame (p : Program) (z child : Mutex.Start) (yes : Bool) : IO Unit := do
  let j := Post.selected yes
  let q := Mutex.Accept.back z j
  let some _ := Post.validate p z j | fail "checked path"
  let some mid := Post.initialPart p j q | fail "checked prefix"
  let some dest := Post.extraPart p j mid | fail "checked extension"
  let some original := Post.restore q j | fail "request"
  let some (who,after) := EchoDetach.run p original | fail "checked release"
  unless who == j && after.grants.workers.isEmpty && dest.data.next == z.data.next &&
      [35,36,37,39].all (fun i => (dest.aux i).isNone) do fail "right leak"
  let some (.shared (.mutex 1)) := dest.aux 12 | fail "parent mutex"
  let some (.shared (.atomic 2)) := dest.aux 17 | fail "parent counter"
  if yes then
    let some (.shared (.mutex 1)) := child.aux 1 | fail "worker mutex"
    let some (.shared (.atomic 2)) := child.aux 2 | fail "worker counter"
    let some (.variant 4 0 [.task 2]) := mid.aux 37 | fail "held right"
    unless original.grants.workers == [(2,14)] && (Post.extraPart p (some 3) mid).isNone &&
        (Post.extraPart p j dest).isNone do fail "wrong or duplicate detach"
  else
    unless original.grants.workers.isEmpty && (Post.extraPart p (some 2) mid).isNone do
      fail "refusal created a worker right"

def main (args : List String) : IO Unit := do
  let rootDir::_ := args | fail "provide Windows Core directory"
  let bs := (← IO.FS.readBinFile (System.FilePath.mk rootDir / "echo.json")).data.toList
  let some (p,s) := Mutex.Accept.Decision.inspect bs | fail "decoded decision"
  let some (_,_,launch,z,child) := Mutex.Accept.inspect p | fail "checked launch"
  let x := registry s grant launch seed 123 history
  let start := x.state child.ctrl .start launch.ctrl
  for yes in [false,true] do
    frame p z child yes
    runBranch Raw.machine p start yes
    runBranch Raw.source p (Network.observe Raw.machine start) yes
  let some f := p.fns[36]? | fail "no detach"
  let wrong := {p with fns := p.fns.set 36 {f with intrinsic := some (.Sync .TaskJoin)}}
  unless (Post.validate wrong z (some 2)).isNone do fail "join substitution"
  let some g := p.fns[32]? | fail "no mutex clone"
  let alias := {p with fns := p.fns.set 32 {g with intrinsic := some (.Sync .TaskDetach)}}
  unless (Post.validate alias z (some 2)).isNone do fail "clone substitution"
  unless (Mutex.Accept.Decision.inspect bs.dropLast).isNone do fail "truncated echo"
  IO.println "Echo grant and denial matched both schedulers at ticks 57, 61, 62, 64 and 66."
  IO.println "Eight short budgets, six wrong scheduler targets, stale rights and malformed controls passed."
