import HostTaskClockForced
import HostTaskRoundForced

/-! The decoded setup fixes the full prefix at every clock beyond
    handoff. Through 56 ticks the terminal selection is a limit fault.
    From tick 57 every schedule reaches the very same launch state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept.Choices (Forced Solo)
variable {a : HostBox.Request emptyObs} {s : Setup} {n : Nat}

def selections (n : Nat) :=
  if n < 33 then count 28 n 0 else if n < 38 then count 33 n 3 else 7

theorem Ready.opened (h : Ready bs p a s) (room : 28 < n) :
    Dispatch.read bs (recap a n) = .handoff s.initial := by
  obtain ⟨f,c,t,opening⟩ := Dispatch.handoff.mp h.start
  have free : s.initial.ctrl.ticks < n := by rw [h.ticks.1]; exact room
  simp only [Dispatch.read,EchoLock.decodeExact,h.decoded]
  exact Dispatch.handoff.mpr ⟨f,c,t,recapped (a := recap a 38) opening free⟩

theorem Ready.early (h : Ready bs p a s) (short : n ≤ 28) :
    ∃ j ticks, Dispatch.read bs (recap a n) = .ordinary (.rejected .limit j ticks) := by
  obtain ⟨_,_,_,opening⟩ := Dispatch.handoff.mp h.start
  obtain ⟨miss,j,ticks,lim⟩ := lateClock (m := n) opening (by rw [h.ticks.1];exact short)
  simp only [Dispatch.read,EchoLock.decodeExact,h.decoded]
  exact ⟨j,ticks,Dispatch.ordinary.mpr ⟨miss,lim⟩⟩

theorem Ready.forced (h : Ready bs p a s) (room : 28 < n) (worker : Raw.Budget) :
    Forced (checkedMachine p (recap a n) worker) (pool s.initial) (selections n)
      (through 57 n (s.table.resume 1 10 s.launch)) := by
  obtain ⟨one,two,three⟩ := h.ticks
  let middle := installed (pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle
  obtain ⟨first,solo⟩ := forceInstall (r := pool s.initial) (start := pool s.initial)
    (n := n) (worker := worker) (k := .mutex) (a := recap a 38)
    h.first (by rw [one,two]) (by rw [one];omega) (Rounds.soloFirst _) .start
  rw [one,two] at first
  unfold selections through
  split
  · rename_i early
    rw [if_pos (by omega)]
    rw [through,if_pos early] at first
    exact first
  rename_i later
  rw [through,if_neg later,count,if_neg (by omega),if_neg (by omega)] at first
  obtain ⟨second,last⟩ := forceInstall (r := middle) (start := pool s.initial)
    (n := n) (worker := worker) (k := .atomic) (a := recap a 38)
    h.second (by rw [two,three]) (by rw [two];omega) solo first
  rw [two,three] at second
  split
  · rename_i early
    rw [if_pos (by omega)]
    rw [through,if_pos early] at second
    exact second
  rename_i later'
  rw [through,if_neg later',count,if_neg (by omega),if_neg (by omega)] at second
  have step := h.admission (n := n) (by omega)
  split
  · rename_i short
    have stop := (step.refused (by rw [h.cost];exact short) worker).1
    exact second.step (stopped last stop)
  rename_i enough
  have progress := (step.accepted (by rw [h.cost];exact Nat.le_of_not_gt enough) worker).1
  exact second.step (last.go progress)

theorem Ready.failed (h : Ready bs p a s) (room : 28 < n) (short : n < 57)
    (worker : Raw.Budget) :
    FailedRun bs p (recap a n) (checkedTail p (recap a n) worker) .limit := by
  have trace := (h.forced room worker).reached
  rw [through,if_pos short] at trace
  refine ⟨s.initial,h.opened room,?_⟩
  have fid : (recap a n).fid = 10 := h.entry
  rw [fid]
  exact trace

#print axioms Ready.opened
#print axioms Ready.early
#print axioms Ready.forced
#print axioms Ready.failed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
