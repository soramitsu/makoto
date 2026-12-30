import HostTaskClockService

/-! Give the entry scan and service separate deadlines. Both
    clocks refer to the original ticks. The service gets no reset.
    For a checked setup, retaining the early handoff and provisioning
    the residual is equivalent to running from scratch at the larger
    allowance, including every fault after the handoff. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Transcript.Startup (After JobSafe job)
variable [Meaning] {a : HostBox.Request emptyObs} {s : Setup}

theorem Ready.fromHandoff (h : Ready bs p a s) (room : 28 < n)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (rest : Mutex.Machine) :
    Coverage.Result p (recap a n) f rest true (Dispatch.read bs (recap a n)) ↔
      let m := machine p (recap a n).budget a.oracle rest
      After m (.running (pool s.initial)) (JobSafe m) := by
  have opened := h.opened room
  rw [opened]
  simp only [Dispatch.read,EchoLock.decodeExact,h.decoded] at opened
  obtain ⟨g,c,t,opening⟩ := Dispatch.handoff.mp opened
  have fid : (recap a n).fid = 10 := h.entry
  cases Option.some.inj ((show p.fns[10]? = some g by rw [← fid];exact opening.function).symm.trans slot)
  have good := Transcript.Startup.exactly (rest := rest) opening
  rw [fid] at good
  have law := fun {z} => Transcript.Startup.progress (p := p) (a := recap a n) (rest := rest)
    (z := z) out
  dsimp only
  constructor
  · intro result z path
    exact law.mp (good.mp result.1 z path)
  · intro safe
    exact ⟨good.mpr (fun z path => law.mpr (safe z path)),by simp⟩

theorem Ready.sameResult (h : Ready bs p a s) (room : 28 < n) (le : n ≤ i)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (worker : Raw.Budget) :
    Coverage.Result p (recap a n) f (provisioned p a i worker) true
      (Dispatch.read bs (recap a n)) ↔
    Coverage.Result p (recap a i) f (checkedTail p (recap a i) worker) true
      (Dispatch.read bs (recap a i)) := by
  rw [h.fromHandoff room slot out,h.fromHandoff (Nat.lt_of_lt_of_le room le) slot out]
  dsimp only
  rw [separate le]
  rfl

theorem Ready.provided (h : Ready bs p a s) (le : n ≤ i)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) (worker : Raw.Budget) :
    Coverage.Result p (recap a n) f (provisioned p a i worker) true
      (Dispatch.read bs (recap a n)) ↔ (28 < n → remaining p a s i worker) := by
  by_cases room : 28 < n
  · rw [h.sameResult room le slot out,h.result slot out]
    exact ⟨fun good _ => good,fun give => give room⟩
  · obtain ⟨j,ticks,stop⟩ := h.early (Nat.le_of_not_lt room)
    rw [stop]
    exact ⟨fun _ earlier => False.elim (room earlier),fun _ => ⟨rfl,rfl⟩⟩


#print axioms Ready.fromHandoff
#print axioms Ready.sameResult
#print axioms Ready.provided
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
