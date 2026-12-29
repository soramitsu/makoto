import HostCellReturn

/-! Both actual parent outcomes before and after the step limit. The
    extra two steps are tested from the suspended state only. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Mutex Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (why : String) : IO α :=
  throw (IO.userError ("Echo post-spawn " ++ why))

private def test (p : Schema.Program) (z : Start) (yes : Bool) : IO Nat := do
  let j := Post.selected yes
  let q := Accept.back z j
  let some (stop,final) := Post.validate p z j | bad "unvalidated cursor"
  let some mid := Post.initialPart p j q | bad "missing first transitions"
  unless stop.ticks == 64 && mid.ctrl.ticks == 64 && spent machine root.budget mid.ctrl &&
      place machine mid.ctrl.live.stack == (if yes then 59 else 58) do bad "unblocked"
  if (Post.walk p root.budget j (Post.later j) mid.ctrl).isSome then bad "original budget advanced"
  if (Post.walk p {root.budget with steps := 65} j (Post.later j) mid.ctrl).isSome then
    bad "advanced with one extra tick"
  let stale := {q with aux := setSlot q.aux 35 none}
  if (Post.initialPart p j stale).isSome then bad "spawn answer absent"
  let occupied := {q with aux := setSlot q.aux 37 (some (.task 99))}
  if (Post.initialPart p j occupied).isSome then bad "overwriting result"
  let some dest := Post.extraPart p j mid | bad "missing extension"
  unless final.ticks == 66 && dest.ctrl.ticks == 66 && dest.data.next == 2 &&
      dest.data.stock == z.data.stock && Post.finished j dest.ctrl &&
      [35,36,37,39].all (fun i => (dest.aux i).isNone) do bad "final shape"
  let some (.shared (.mutex 1)) := dest.aux 12 | bad "lost mutex"
  let some (.shared (.atomic 2)) := dest.aux 17 | bad "lost counter"
  let some (id,snapshot) := EchoDetach.run p (Post.working q j) | bad "no local outcome"
  unless id == j && snapshot.grants.workers.isEmpty do bad "unreleased right"
  if yes then
    let some (.variant 4 0 [.task 2]) := mid.aux 37 | bad "missing task in result"
    if (Post.extraPart p (some 3) mid).isSome then bad "wrong worker right"
    if (Post.extraPart p none mid).isSome then bad "lost worker right"
    unless (dest.aux 38).isNone && place machine dest.ctrl.live.stack == 32 do bad "detach"
  else
    let some (.record 3 []) := mid.aux 38 | bad "missing refusal"
    if (mid.aux 37).isSome then bad "constructed result too early"
    if (Post.extraPart p j {mid with aux := setSlot mid.aux 38 none}).isSome then bad "absent error"
    if (Post.extraPart p (some 2) mid).isSome then bad "spurious task"
    unless place machine dest.ctrl.live.stack == 61 do bad "failed close location"
  return 6

def main (paths : List String) : IO Unit := do
  let [file] := paths | bad "expected echo.json"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  let some (_,_,_,z,_) := Accept.inspect p | bad "scheduler"
  let some _ := EchoParent.Launch.inspect p | bad "symbolic inputs"
  let grants ← test p z true
  let refusals ← test p z false
  let some g := p.fns[36]? | bad "detach function"
  let broken := {p with fns := p.fns.set 36 {g with intrinsic := none}}
  if (Post.validate broken z (some 2)).isSome then bad "invalid detach accepted"
  IO.println s!"Echo post-spawn: start=62 limit=64 grant=59 refusal=58 extended=66 detached=32 close=61 controls={grants+refusals+1}"
