import HostCellOwners

/-! Count projected aliases on the actual scheduled Echo pools. Distinct
    wrapper names distinguish the two cells. A constant naming function
    tests multiplicity only, without identifying a physical wrapper. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (grant)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo owners " ++ why))

private def step (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) (yes : Bool := false) :
    IO Mutex.Table := do
  let some t := Tasks.Selection.select m r i {grant := yes} | bad s!"missing task {i} transition"
  return t

private def thread (r : Mutex.Table) (i tag : Nat) : IO Mutex.Start := do
  let some (.live t q) := r.tasks.read i | bad s!"lost task {i}"
  unless t == tag do bad s!"wrong task {i} tag"
  return q

private def separateNames := Accept.Owners.view (fun i => 10+i)
private def oneName := Accept.Owners.view (fun _ => 11)

private def counts (r : Mutex.Table) (mu atom : Nat) : Bool :=
  separateNames.count r.tasks 11 == mu && separateNames.count r.tasks 12 == atom &&
  oneName.count r.tasks 11 == mu+atom && oneName.count r.tasks 12 == 0 &&
  [0,1,2,13].all fun i => separateNames.count r.tasks i == 0 && oneName.count r.tasks i == 0

private def slots (r : Mutex.Table) (i : Nat) (q : Mutex.Start) (a b : Nat) : IO Unit := do
  let some (.shared (.mutex 1)) := q.aux a | bad s!"lost mutex on task {i}"
  let some (.shared (.atomic 2)) := q.aux b | bad s!"lost counter on task {i}"
  unless (store q).locals[a]? == some Full.empty && (store q).locals[b]? == some Full.empty &&
      separateNames.ids (r.tasks.read i) == [11,12] &&
      oneName.ids (r.tasks.read i) == [11,11] do bad s!"projected slots on task {i}"

private def snapshot (r : Mutex.Table) (ticks : Nat) (worker : Option Nat) : IO Unit := do
  let q ← thread r 1 10
  slots r 1 q 12 17
  let copies := if worker.isSome then 2 else 1
  unless r.cells.next == 3 && q.ctrl.ticks == ticks && q.ctrl.live.fid == 10 &&
      Tasks.Selection.readCell r 1 .mutex 2 == some (EchoLock.stats 0 0) &&
      Tasks.Selection.readCell r 2 .atomic 3 == some (EchoCounter.word 0) &&
      r.tasks.next == copies+1 && counts r copies copies do bad s!"pool at tick {ticks}"
  match worker with
  | none => if (r.tasks.read 2).isSome then bad "unexpected child"
  | some fn =>
    let c ← thread r 2 14
    slots r 2 c 1 2
    unless c.ctrl.live.fid == fn && c.data.host.calls.live.fid == fn &&
        c.ctrl.ticks == (if fn == 14 then 0 else 1) do bad "wrong child cursor"

/-- Alter only the observed pools. No transition from a forged pool is
    assumed legal. Compare exact cardinalities in addition to detecting
    disagreement with the good pool. -/
private def controls (r : Mutex.Table) : IO Unit := do
  let p ← thread r 1 10
  let c ← thread r 2 14
  let lostParent := r.resume 1 10 {p with aux := setSlot p.aux 12 none}
  let lostChild := r.resume 2 14 {c with aux := setSlot c.aux 2 none}
  for (edit,mu,atom) in [(lostParent,1,2),(lostChild,2,1)] do
    unless counts edit mu atom && !counts edit 2 2 && oneName.count edit.tasks 11 == 3 do
      bad "missing alias went unnoticed"
  let mut extras := 0
  for i in [:48] do
    if i != 12 && i != 17 then
      let edit := r.resume 1 10 {p with aux := setSlot p.aux i (p.aux 17)}
      unless counts edit 2 3 do bad s!"extra parent alias at {i}"
      extras := extras + 1
    if i != 1 && i != 2 then
      let edit := r.resume 2 14 {c with aux := setSlot c.aux i (c.aux 1)}
      unless counts edit 3 2 do bad s!"extra worker alias at {i}"
      extras := extras + 1
  unless extras == 92 do bad "incomplete slot coverage"
  let swapped := r.resume 2 14 {c with aux := setSlot c.aux 2 (c.aux 1)}
  unless counts swapped 3 1 && !counts swapped 2 2 && oneName.count swapped.tasks 11 == 4 do
    bad "the distinct names must detect substitution with unchanged total"

def main (files : List String) : IO Unit := do
  let [file] := files | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some (s,_,_,_,_) := Accept.inspect p | bad "unchecked scheduler"
  unless (EchoParent.Launch.inspect p).isSome do bad "missing launch contract"
  let m := Mutex.combined p grant (Accept.rest p (locateAt p grant))
  let mut setup := s.firstPool
  for _ in [:6] do setup ← step m setup 1
  snapshot setup 38 none
  let before ← step m setup 1
  snapshot before 57 none
  let refused ← step m before 1 false
  snapshot refused 62 none
  snapshot (← step m refused 1) 64 none
  let passed ← step m before 1 true
  snapshot passed 62 (some 14)
  let parent ← step m passed 1
  let child ← step m passed 2
  snapshot parent 64 (some 14)
  snapshot child 62 (some 7)
  snapshot (← step m parent 2) 64 (some 7)
  snapshot (← step m child 1) 64 (some 7)
  controls passed
  IO.println "Echo owners: 9 pools, 2 orders, separate=1+1/2+2, combined=2/4"
  IO.println "Detected 2 missing aliases, 92 extra aliases and 1 same-total substitution."
