import HostMixedScheduler

/-! Specialize to the exact reviewed parent request (including its
    host tape) and the mutex and atomic setup driver. Both denials
    exit with code 2. All allocation oracles are quantified. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

variable {chain : Mutex.Chain} {o : Heap.Oracle} {rest : Mutex.Machine}

theorem opened (ok : Entry.inspect bs = some (p,chain)) (dec : Raw.decodeAll bs = some p)
    (slot : p.fns[10]? = some f) (o : Heap.Oracle) :
    Dispatch.read bs (original o) = .handoff chain.first.before ∧
    ∃ c t, Opening p (original o) chain.first.before f c t := by
  have hand := ((Entry.exercised ok).2 o).1
  obtain ⟨g,c,t,start⟩ := open_iff.mp hand
  have pos : p.fns[10]? = some g := start.function
  cases Option.some.inj (pos.symm.trans slot)
  refine ⟨?_,c,t,start⟩
  rw [Dispatch.splitRead dec,hand]
  rfl

variable [Meaning]

theorem denied {obs : Machine.Obs} (out : f.ensures = []) (a : HostBox.Request obs)
    (p : Schema.Program) (rest : Driver obs) (v : Raw.Full.Value) :
    After (machine p a.budget a.oracle rest) (.exit v) (job p f a rest) := by
  intro z path
  rcases front path with rfl | ⟨_,next,_⟩
  · refine ⟨by simp,by simp,⟨fun _ => ⟨v,rfl⟩,?_⟩,fun _ _ _ => promised out _ _ _⟩
    intro _ y step
    cases step with
    | jobs go => cases go
  · cases next

def Suffix (p : Schema.Program) (f : Func) (chain : Mutex.Chain)
    (o : Heap.Oracle) (rest : Mutex.Machine) : Prop :=
  After (Constructor.Echo.run p o rest) (.running (chain.finished o))
    (job p f (original o) (Constructor.Echo.choices p rest))

theorem setup (ok : Entry.inspect bs = some (p,chain)) (dec : Raw.decodeAll bs = some p)
    (slot : p.fns[10]? = some f) (out : f.ensures = []) :
    Service.Correct p (original o) f (Constructor.Echo.choices p rest)
        (Dispatch.read bs (original o)) ↔
      (o 0 = true → o 1 = true → Suffix p f chain o rest) := by
  obtain ⟨start,c,t,opening⟩ := opened ok dec slot o
  have forced := ((Entry.exercised ok).2 o).2 rest
  have progress : ∀ r z, Tasks.Step (Constructor.Echo.run p o rest) (.running r) z →
      job p f (original o) (Constructor.Echo.choices p rest) (.running r) :=
    fun _ _ step => continues (a := original o) (rest := Constructor.Echo.choices p rest) step
  rw [start,exactly opening]
  change After (Constructor.Echo.run p o rest) (.running chain.firstPool)
    (job p f (original o) (Constructor.Echo.choices p rest)) ↔ _
  rw [shift forced progress,Mutex.terminal]
  split
  · rename_i both
    obtain ⟨mu,atomic⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨fun safe _ _ => safe,fun safe => safe mu atomic⟩
  · rename_i failed
    exact ⟨fun _ mu atomic => False.elim (failed (Bool.and_eq_true_iff.mpr ⟨mu,atomic⟩)),
      fun _ => denied out (original o) p (Constructor.Echo.choices p rest) (number 2 .U8)⟩

#print axioms opened
#print axioms denied
#print axioms setup
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
