import HostTaskClockRun

/-! Compare the decoded setup with actual task selections at the
    last underpaid clock, exact payment, and longer clocks. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Mutex.Accept (runPathAt sharedCopy)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo listener setup " ++ msg))

private def held (r : Mutex.Table) (u : Mutex.Start) (after : Nat) : IO Unit := do
  let some ⟨.mutex,2,_⟩ := r.cells.read 1 | bad "mutex"
  let some ⟨.atomic,3,_⟩ := r.cells.read 2 | bad "counter"
  unless r.cells.next == 3 && r.tasks.next == 2 && u.data.next == after do bad "cursor"
  let some (.shared (.mutex 1)) := u.aux 12 | bad "mutex reference"
  let some (.shared (.atomic 2)) := u.aux 17 | bad "atomic reference"
  if (u.aux 9).isSome || (u.aux 14).isSome then bad "stale option"

private def atClock (p : Schema.Program) (base : HostBox.Request emptyObs)
    (s : Clock.Setup) (n : Nat) : IO Unit := do
  let a := Entry.recap base n
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  let m := Clock.checkedMachine p a root.budget
  let some (.running r) := execute m (Tasks.initial a.fid q) (List.replicate 6 (1,false))
    | bad s!"missing table at {n}"
  let some (.live 10 u) := r.tasks.read 1 | bad "missing parent"
  unless u.ctrl.ticks == 38 do bad "tick after constructors"
  held r u (a.next+2)
  let some f := p.fns[10]? | bad "no decoded body"
  let actual := runPathAt a.budget p f Clock.sites s.parent
  let next := execute m (.running r) [(1,false)]
  if n < 57 then
    if actual.isSome then bad "short raw path"
    let some (.fault .limit) := next | bad "wrong cutoff"
  else
    let some paid := actual | bad "unpaid path"
    let some (.running t) := next | bad "failed accept"
    let some (.live 10 v) := t.tasks.read 1 | bad "absent launch"
    unless sharedCopy v && sharedCopy paid && v.ctrl.ticks == 57 && paid.ctrl.ticks == 57 do
      bad "wrong shared copy"
    held t v (a.next+2)

def main (args : List String) : IO Unit := do
  let [path] := args.filter (·.endsWith "echo.json") | bad "expected Echo Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let base := Clock.packet
  let some (p,s) := Clock.setup bs base | bad "setup"
  let a := Entry.recap base 38
  let deny := {a with oracle := fun _ => false}
  let .ordinary (.rejected .limit ..) := Entry.Dispatch.start p {a with fuel := 0}
    | bad "missing fuel limit"
  if (Clock.install p deny s.initial 1 .mutex).isSome then bad "first denial"
  if (Clock.install p deny s.middle 2 .atomic).isSome then bad "second denial"
  if (Clock.install p a s.initial 1 .atomic).isSome then bad "wrong first kind"
  if (Clock.install p a s.middle 2 .mutex).isSome then bad "wrong second kind"
  let some f := p.fns[10]? | bad "entry function"
  if (runPathAt root.budget p f (24 :: Clock.sites.tail) s.parent).isSome then bad "bad site"
  if (Growth.admission p {s.parent with ctrl := {s.parent.ctrl with ticks := 37}}).isSome then
    bad "premature admission"
  for n in [38,39,44,45,46,55,56,57,58,64,128] do atClock p base s n
  let offset := {base with next := 7,oracle := fun i => i == 7 || i == 8}
  let some (p',s') := Clock.setup bs offset | bad "shifted setup"
  for n in [56,57] do atClock p' offset s' n
  IO.println ("Echo listener checked a 26-site path on 8 short clocks and 5 paid clocks, " ++
    "preserved both cells at 2 allocation offsets and rejected 7 changes.")
