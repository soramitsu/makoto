import HostMixedCounterTwice

/-! The mutable allocation cursor comes from the active parent.
    Force caller and service policies to disagree there and use a
    different cursor on the service packet. Check both sides of the
    cutoff at the constructor and again at publication. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision
open FirstWrap.Counter
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo short counter " ++ msg))

private def live (t : Mutex.Table) : IO Mutex.Start := do
  let some (.live 10 a) := t.tasks.read 1 | bad "parent slot"
  unless (t.tasks.read 2).isNone && t.tasks.next == 2 do bad "extra task"
  return a

private def turn (m : Mutex.Machine) (t : Mutex.Table) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m t 1 {} | bad "counter turn"
  return u

private def check (p : Schema.Program) (a : Mutex.Start) (cursor n minimum slice : Nat)
    (grant : Bool) : IO Unit := do
  let o := fun i => if i == cursor then true else if i == cursor+1 then grant else !grant
  let other := fun i => if i == cursor then false else if i == cursor+1 then !grant else grant
  let b : Raw.Budget := ⟨a.ctrl.ticks+n,3⟩
  let req := {Clock.packet with oracle := o, next := cursor, budget := b}
  let service := {Clock.packet with oracle := other, next := cursor+19, budget := ⟨1,3⟩}
  let d := FirstWrap.serving p service 3 minimum slice root.budget
  let m := Constructor.machine p req.budget req.oracle d
  let some (.running t) := execute m (Tasks.initial 10 a) (List.replicate 3 (1,!grant)) |
    bad "first switch"
  let v ← live t
  let some (.shared (.mutex 1)) := v.aux 12 | bad "mutex"
  unless v.data.next == cursor+1 && v.ctrl.ticks == a.ctrl.ticks+5 &&
      (Constructor.make p b v).isSome == (n ≥ 6) do bad "constructor cutoff"
  let after ← turn m t
  let w ← live after
  let some (.atomic 2) := w.aux 13 | bad "raw counter"
  unless w.ctrl.ticks == a.ctrl.ticks+6 && w.data.next == cursor+1 &&
      (Constructor.wrapper p b w).isSome == (n ≥ 7) do bad "publication cutoff"
  let endTable ← turn m after
  let actual ← live endTable
  let expected := if n ≥ 7 then grant else !grant
  let ref := Renew.funded req service a.ctrl.ticks
  unless ref.oracle cursor && ref.oracle (cursor+1) == expected &&
      ref.oracle (cursor+2) == req.oracle (cursor+2) &&
      Renew.policy req service w == expected do bad "allocator selection"
  let wanted ← live (finish p ref v t)
  let some ⟨.mutex,2,stats⟩ := endTable.cells.read 1 | bad "first cell"
  let some ⟨.atomic,3,word⟩ := endTable.cells.read 2 | bad "second cell"
  unless stats == EchoLock.stats 0 0 && word == EchoCounter.word 0 &&
      endTable.cells.next == 3 && (CellStep.store actual).locals == (CellStep.store wanted).locals do
    bad "registry"
  for z in [actual,wanted] do
    let some (.shared (.mutex 1)) := z.aux 12 | bad "lost first handle"
    unless z.ctrl.ticks == a.ctrl.ticks+7 && z.data.next == cursor+2 &&
        (z.aux 13).isNone && z.data.stock == a.data.stock &&
        Raw.Full.place Raw.machine z.ctrl.live.stack == 20 do bad "publication"
    match z.aux 14 with
    | some (.optional none) => if expected then bad "refused grant"
    | some (.optional (some (.shared (.atomic 2)))) => unless expected do bad "granted refusal"
    | _ => bad "option"
  match m.dispatch actual with
  | .next paid =>
    let some (.shared (.mutex 1)) := paid.aux 12 | bad "switched mutex"
    let some (.shared (.atomic 2)) := paid.aux 17 | bad "switched counter"
    unless expected && paid.ctrl.ticks == a.ctrl.ticks+10 && paid.data.next == cursor+2 &&
        (paid.aux 14).isNone && place Raw.machine paid.ctrl.live.stack == 25 do bad "paid option"
  | .ret status =>
    unless !expected && status == number 2 .U8 do bad "refusal"
    let some (z,some out) := unwrap p ⟨a.ctrl.ticks+10,3⟩ actual .atomic | bad "cleanup"
    unless (z.aux 12).isNone && (z.aux 14).isNone && z.ctrl.ticks == a.ctrl.ticks+10 &&
        z.data.next == cursor+2 && out == status do bad "held on refusal"
  | _ => bad "waiting switch"
  let short := FirstWrap.serving p service 3 0 0 root.budget
  let shortDriver := Constructor.machine p b o short
  if n ≤ 5 then
    let .fault .limit := shortDriver.dispatch v | bad "short constructor service"
  if n ≤ 6 then
    let .fault .limit := shortDriver.dispatch w | bad "short wrapper service"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless FirstWrap.Counter.checked p do bad "source"
  let mut fromCaller := 0
  let mut fromService := 0
  let mut controls := 0
  for cursor in [0,23] do
    let some (_,s) := Clock.setup bs {Clock.packet with next := cursor} | bad "setup"
    for grant in [false,true] do
      for (minimum,slice) in [(0,3),(57,13)] do
        for n in [2,5,6,7,9] do
          check p s.initial cursor n minimum slice grant
          if n ≥ 7 then fromCaller := fromCaller+1 else fromService := fromService+1
          controls := controls + (if n ≤ 5 then 2 else if n == 6 then 1 else 0)
  unless (fromCaller,fromService,controls) == (16,24,40) do bad "counts"
  IO.println "Echo short counter 16 caller and 24 service publications with opposing oracles. Checked 20 continuations and 20 cleanups. Rejected 40 unfunded service turns."
