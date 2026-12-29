import HostTaskRoundIssuer

/-! Interrupt each of three parent rounds between individual selections.
    Both workers return while the parent is still converting a reply. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo running suffix " ++ msg))

private def marker (q : Mutex.Start) : Bool :=
  match q.aux 1 with
  | some (.shared (.mutex _)) => true
  | _ => false

private def permitted (i : Nat) : Mutex.Act → Bool
  | .spawn 14 _ _ => i == 1
  | .spawn .. | .join .. => false
  | _ => true

private def tick (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) (yes : Bool := false) :
    IO Mutex.Table := do
  let some (.live _ q) := r.tasks.read i | bad "inactive selection"
  let act := m.dispatch q
  unless permitted i act do bad "wrong issuer"
  let growth := match act with
    | .spawn .. => if yes then 1 else 0
    | _ => 0
  let some (.running t) := Coverage.execute m (.running r) [(i,yes)] | bad "lost action"
  let some (.live 10 _) := t.tasks.read 1 | bad "lost parent"
  unless t.tasks.next == r.tasks.next + growth do bad "unexpected task cursor"
  unless (t.tasks.read 0).isNone && (t.tasks.read t.tasks.next).isNone do bad "bounds"
  for id in [2:t.tasks.next] do
    match t.tasks.read id with
    | some (.live 14 w) => unless marker w do bad "lost worker mutex"
    | some (.done 14 x) => unless x == Raw.Full.unit do bad "result"
    | _ => bad "worker hole or wrong tag"
  return t

private def child (r : Mutex.Table) (i : Nat) : IO Unit := do
  let some (.live 14 c) := r.tasks.read i | bad "missing launch"
  let some (.shared (.mutex 1)) := c.aux 1 | bad "mutex"
  let some (.shared (.atomic 2)) := c.aux 2 | bad "counter"
  unless c.ctrl.live.fid == 14 && c.ctrl.ticks == 0 && r.tasks.next == i+1 do bad "entry"

def main (paths : List String) : IO Unit := do
  let [file] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let a := {Growth.input with budget := {root.budget with steps := 300}}
  let some (p,r) := Rounds.release bs a [] | bad "entry"
  let m := Rounds.fullDriver p a
  unless (Coverage.execute m (.running r) [(1,false),(2,false)]).isNone do bad "unissued"
  let one ← tick m r 1 true
  child one 2
  let some (.live 10 issuer) := r.tasks.read 1 | bad "issuer"
  let some (.live 14 fresh) := one.tasks.read 2 | bad "fresh row"
  if permitted 2 (m.dispatch issuer) then bad "worker accepted as issuer"
  if marker {fresh with aux := setSlot fresh.aux 1 none} then bad "missing mutex"
  let two ← tick m one 2
  let three ← tick m two 1
  let four ← tick m three 2
  let five ← tick m four 1
  let six ← tick m five 1 false
  let seven ← tick m six 2
  let eight ← tick m seven 1
  let nine ← tick m eight 1
  let ten ← tick m nine 1
  let eleven ← tick m ten 1 true
  child eleven 3
  let twelve ← tick m eleven 3
  let thirteen ← tick m twelve 1
  let fourteen ← tick m thirteen 3
  let fifteen ← tick m fourteen 3
  let last ← tick m fifteen 1
  let stamp := Rounds.ending ⟨0,0,0⟩ [(true,0),(false,0),(true,0)]
  unless Rounds.synchronized last stamp && last.tasks.next == 4 &&
      Tasks.Selection.readCell last 2 .atomic 3 == some (Rounds.residue 3) do bad "final"
  for i in [2,3] do
    let some (.done 14 _) := last.tasks.read i | bad "lost result"
    unless (Coverage.execute m (.running last) [(i,false)]).isNone do bad "reused result"
  IO.println "Echo tracked 16 selections across 3 interrupted rounds. Only the parent launched workers. Both workers kept a mutex until return. Refused missing mutex, wrong issuer, unissued and completed tasks."
