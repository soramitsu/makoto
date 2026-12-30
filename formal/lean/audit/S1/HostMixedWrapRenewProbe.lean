import HostMixedCounterCertificate

/-! Stop the caller after one constructor. The service uses the
    active parent's cursor for both publications. Force its own packet
    cursor and the caller oracle to give the opposite answers. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Reader.Limit.Decision
open FirstWrap.Counter
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo short first wrapper " ++ msg))

private def live (t : Mutex.Table) : IO Mutex.Start := do
  let some (.live 10 a) := t.tasks.read 1 | bad "parent slot"
  unless (t.tasks.read 2).isNone && t.tasks.next == 2 do bad "extra task"
  return a

private def turn (m : Mutex.Machine) (t : Mutex.Table) : IO Mutex.Table := do
  let some u := Tasks.Selection.select m t 1 {} | bad "scheduler turn"
  return u

private def check (p : Schema.Program) (a : Mutex.Start) (cursor minimum slice : Nat)
    (first second : Bool) : IO Unit := do
  let o := fun i => if i == cursor then !first else if i == cursor+1 then !second else true
  let other := fun i => if i == cursor then first else if i == cursor+1 then second
    else if i == cursor+19 then !first else if i == cursor+20 then !second else false
  let b : Raw.Budget := ⟨a.ctrl.ticks+1,3⟩
  let req := {Clock.packet with oracle := o, next := cursor, budget := b}
  let service := {Clock.packet with oracle := other, next := cursor+19, budget := ⟨1,3⟩}
  let d := FirstWrap.serving p service 3 minimum slice root.budget
  let m := Constructor.machine p req.budget req.oracle d
  let ref := FirstWrap.Renew.reference req service a.ctrl.ticks
  unless ref.oracle cursor == first && ref.oracle (cursor+1) == second &&
      ref.oracle (cursor+2) == req.oracle (cursor+2) do bad "allocator selection"
  unless Both.allows req service a.ctrl.ticks 1 0 == first &&
      Both.allows req service a.ctrl.ticks 6 1 == second do bad "allocation rule"
  let some j := Constructor.make p b a | bad "caller constructor"
  let one ← turn m (Coverage.Transcript.Startup.Offset.Alone.freshTable a)
  let raw ← live one
  let some (.mutex 1) := raw.aux 8 | bad "raw mutex"
  unless raw.ctrl.ticks == a.ctrl.ticks+1 && raw.data.next == cursor &&
      (Constructor.wrapper p b raw).isNone do bad "caller cutoff"
  let short := FirstWrap.serving p service 3 0 0 root.budget
  let .fault .limit := (Constructor.machine p b o short).dispatch raw | bad "short service"
  let two ← turn m one
  let u ← live two
  let published ← live (FirstWrap.resume p ref a j)
  let some ⟨.mutex,2,stats⟩ := two.cells.read 1 | bad "resident mutex"
  unless stats == EchoLock.stats 0 0 && two.cells.next == 2 &&
      (CellStep.store u).locals == (CellStep.store published).locals do bad "first registry"
  for z in [u,published] do
    unless z.ctrl.ticks == a.ctrl.ticks+2 && z.data.next == cursor+1 &&
        (z.aux 8).isNone && z.data.stock == a.data.stock do bad "first publication"
    match z.aux 9 with
    | some (.optional none) => if first then bad "refused mutex"
    | some (.optional (some (.shared (.mutex 1)))) => unless first do bad "granted mutex"
    | _ => bad "first option"
  unless first do
    let .ret reply := m.dispatch u | bad "wrong exit"
    unless reply == number 2 .U8 do bad "wrong status"
    return
  let t ← turn m two
  let v ← live t
  let some (.shared (.mutex 1)) := v.aux 12 | bad "mutex"
  unless v.data.next == cursor+1 && v.ctrl.ticks == a.ctrl.ticks+5 &&
      (Constructor.make p b v).isNone do bad "constructor cutoff"
  let after ← turn m t
  let w ← live after
  let some (.atomic 2) := w.aux 13 | bad "raw counter"
  unless w.ctrl.ticks == a.ctrl.ticks+6 && w.data.next == cursor+1 &&
      (Constructor.wrapper p b w).isNone do bad "publication cutoff"
  let endTable ← turn m after
  let actual ← live endTable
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
    | some (.optional none) => if second then bad "refused grant"
    | some (.optional (some (.shared (.atomic 2)))) => unless second do bad "granted refusal"
    | _ => bad "option"

  unless second do
    let .ret status := m.dispatch actual | bad "second refusal"
    unless status == number 2 .U8 do bad "wrong second status"
    return
  let some f := p.fns[10]? | bad "missing parent"
  let some body := f.body | bad "missing body"
  let scheduled ← turn m endTable
  let expected := launch a j body
  for table in [scheduled,expected] do
    let parent ← live table
    let some (.shared (.mutex 1)) := parent.aux 12 | bad "parent mutex"
    let some (.shared (.atomic 2)) := parent.aux 17 | bad "parent counter"
    unless parent.ctrl.ticks == a.ctrl.ticks+10 && parent.data.next == cursor+2 &&
        (parent.aux 9).isNone && (parent.aux 14).isNone &&
        parent.data.stock == a.data.stock && place Raw.machine parent.ctrl.live.stack == 25 &&
        Tasks.Selection.readCell table 1 .mutex 2 == some stats &&
        Tasks.Selection.readCell table 2 .atomic 3 == some word &&
        (store parent).locals == j.rest.locals && table.cells.next == 3 do bad "parent state"

def main (files : List String) : IO Unit := do
  let [file] := files.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile file).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless FirstWrap.Counter.checked p do bad "source"
  let mut refusedCount := 0
  let mut grantedCount := 0
  let mut deniedCount := 0
  for cursor in [0,23] do
    let some (_,s) := Clock.setup bs {Clock.packet with next := cursor} | bad "setup"
    for first in [false,true] do
      for second in [false,true] do
        for (minimum,slice) in [(0,3),(57,13)] do
          for tick in [s.initial.ctrl.ticks,37,66] do
            let a := {s.initial with ctrl := {s.initial.ctrl with ticks := tick}}
            check p a cursor minimum slice first second
            if !first then refusedCount := refusedCount+1
            else if second then grantedCount := grantedCount+1 else deniedCount := deniedCount+1
  unless (refusedCount,grantedCount,deniedCount) == (24,12,12) do bad "counts"
  IO.println "Echo short first wrapper 24 mutex refusals, 12 counter grants and 12 counter refusals with opposing oracles. Rejected 48 unfunded service turns."
