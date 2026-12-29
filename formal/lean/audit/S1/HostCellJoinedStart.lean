import HostCellJoinedBoot

/-! Give the actual length of the path into the scheduler. This
    also permits lifting a specific worker launch to the original
    entry, including both the ordinary and the scheduled steps. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {o : Heap.Oracle} {tape : Race.Tape}
    {s : Chain} {c y : Ctrl} {m u : World} {bs : List UInt8} {k n : Nat}
    {t : Store}

theorem starts (dec : Decision.inspect bs = some (p,s))
    (slot : p.fns[10]? = some f) (start : Raw.beginAt Raw.machine p 10 = some c)
    (prepare : Calls.prepare p f [] = some t) :
    ∃ k, k ≤ 64 ∧ Path (Step p f o tape) (entry f c t) k (.jobs (.running s.firstPool)) := by
  obtain ⟨_,_,_,fn,first,frame,run⟩ := (reached dec).state
  cases Option.some.inj (slot.symm.trans fn)
  cases Option.some.inj (start.symm.trans first)
  cases Option.some.inj (prepare.symm.trans frame)
  obtain ⟨steps,lt,path⟩ := (run o).trace
  obtain ⟨tick,nextAt⟩ := switch (run o)
  refine ⟨steps+1,lt,.more (ordinary path (by rw [tick]; decide) tape).2.1 ?_⟩
  rw [Chain.firstPool,← nextAt]
  exact .core

theorem scheduledPath {r a : State}
    (pre : Path (Step p f o tape) (entry f c t) k (.jobs r))
    (run : Tasks.Reachable (Race.system p tape o) r a) :
    ∃ n, Path (Step p f o tape) (entry f c t) n (.jobs a) := by
  induction run with
  | refl => exact ⟨k,pre⟩
  | step _ last ih =>
    obtain ⟨_,before⟩ := ih
    exact ⟨_,.more before (.jobs last)⟩

#print axioms starts
#print axioms scheduledPath

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
