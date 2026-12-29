import HostWorkerRecheck
import HostTaskRoundWorkerCut

/-! A clock-respecting waiter, its first child and an uninterrupted
    worker run. Check both the parent and worker refusal boundaries. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Constructor.Entry.Dispatch.Rules.Levels Coverage
open Coverage.Transcript.Startup.Offset.Ceiling
open Mutex.Accept.Continuous.Duration
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Echo waiter " ++ msg))

private def input : Machine.Tape emptyObs := fun i site =>
  if i < 2 then
    let xs := (if i == 0 then "" else "2").toUTF8.data.toList
    let r : Host.Reply := ⟨xs.length,xs.map UInt8.toFin ++ List.replicate (8-xs.length) 0⟩
    if ok : Host.Admitted emptyObs site.call site.initial r then ⟨r,ok⟩
    else Host.fallback emptyObs site.call site.initial
  else Rounds.oneByte i site

def main (paths : List String) : IO Unit := do
  let [path] := paths.filter (·.endsWith "echo.json") | bad "input"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bs | bad "decode"
  unless layout p && clearEntry p do bad "code"
  let a := HostReserve.VC.actual (budgets root 92 75) grant input
  let b : Raw.Budget := ⟨106,4⟩
  let .handoff q := Entry.Dispatch.start p a | bad "handoff"
  let m := withWaiter p a 3 57 20 b 75 grant
  let some r := schedule p b m (List.replicate 6 (1,false)) (Rounds.freshPool q) |
    bad "initial cells"
  let some (.live 10 w) := r.tasks.read 1 | bad "parent"
  unless q.ctrl.ticks == 74 && w.ctrl.ticks == 84 do bad "waiter site"
  let .fault .limit := (withWaiter p a 3 57 6 b 75 grant).dispatch w | bad "six ticks"
  let .next v := (withWaiter p a 3 57 7 b 75 grant).dispatch w | bad "seven ticks"
  unless v.ctrl.ticks == 91 do bad "waiter price"
  let some t := schedule p b m [(1,false),(1,false),(1,true)] r | bad "grant"
  let some (.live 14 c) := t.tasks.read 2 | bad "child"
  unless c.ctrl.ticks == 0 && t.tasks.next == 3 do bad "birth"
  let .fault .invalid := m.dispatch c | bad "old positive entry"
  let some (descriptor,waiter) := capture c | bad "snapshot"
  unless 0 < descriptor && waiter == 1 && c.data.host.calls.room == 3 do bad "waiter id"
  if (activate p ⟨106,3⟩ c).isSome || (activate p ⟨0,4⟩ c).isSome ||
      (activate p b {c with aux := setSlot c.aux 1 none}).isSome then bad "forged entry"
  let fixed := enable p b m
  let some locked := schedule p b fixed [(2,false),(2,false)] t | bad "worker payment"
  let some (.live 14 atLock) := locked.tasks.read 2 | bad "worker callback"
  let some afterCounter := schedule p b fixed [(2,false)] locked | bad "counter"
  let some (.live 14 atEnd) := afterCounter.tasks.read 2 | bad "worker after increment"
  unless atLock.ctrl.ticks == 94 && atEnd.ctrl.ticks == 99 && afterCounter.tasks.next == 3 &&
      (store atEnd).locals[3]? == some (number 1 .U64) do bad "worker progress"
  let quiet := HostReserve.VC.actual (budgets root 32 29) grant Rounds.oneByte
  let .handoff quietStart := Entry.Dispatch.start p quiet | bad "quiet handoff"
  let base := withWaiter p quiet 3 57 20 b 29 grant
  let some pool := schedule p b base (List.replicate 7 (1,false) ++ [(1,true)])
    (Rounds.freshPool quietStart) | bad "quiet birth"
  let some (.live 14 other) := pool.tasks.read 2 | bad "quiet fresh"
  let .fault .invalid := base.dispatch other | bad "old depth acceptance"
  let some retired := schedule p b (enable p b base) (List.replicate 4 (2,false)) pool |
    bad "quiet worker"
  let some (.done 14 x) := retired.tasks.read 2 | bad "retirement"
  unless x == Raw.Full.unit && retired.tasks.next == pool.tasks.next do bad "worker fork"
  let short : Raw.Budget := ⟨105,4⟩
  let limited := enable p short (withWaiter p quiet 3 57 20 short 29 grant)
  unless (schedule p short limited (List.replicate 4 (2,false)) pool).isNone do bad "short worker"
  IO.println ("Echo checked the positive waiter at 84 and 91, two refused entries followed " ++
    "by Core calls, positive-worker ticks 94 and 99, a four-turn quiet retirement and five controls.")
