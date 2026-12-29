import HostCellFiniteReturn
import HostCellRunThreshold

/-! One allowance for the entire parent, including both shared drops.
    The smaller allowance is a check of necessity on the same advice. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {s : Chain} {z child g a u : Start} {last : Ctrl}

structure Execution (p : Schema.Program) (c : Ctrl) (xs : List Raw.Advice)
    (last : Ctrl) : Prop where
  start : Raw.beginAt Raw.machine p 10 = some c
  steps : xs.length = 167
  ticks : last.ticks = 132
  ran : Raw.run Raw.machine p enough c xs = (.returned,last)
  source : Raw.run Raw.source p enough (Raw.erase Raw.machine c) xs =
    (.returned,Raw.erase Raw.machine last)
  sufficient : ∀ b : Raw.Budget, b.depth = 3 → 132 ≤ b.steps →
    Raw.run Raw.machine p b c xs = (.returned,last)
  needed : ∀ b : Raw.Budget, b.depth = 3 → b.steps < 132 →
    (Raw.run Raw.machine p b c xs).1 = .abort .steps

theorem execution (cert : Detach.Checked p f s z child g)
    (cut : Detach.Cutoff p f g 1 a u) (straight : Detach.tailSites a = [])
    (endAt : Ended p f u last) : ∃ c xs, Execution p c xs last := by
  obtain ⟨c,xs,begin,len,run⟩ := Trace.toSpawn cert.spawn
  obtain ⟨ys,size,continued⟩ := afterGrant cert cut
  rw [straight] at size
  let all := (xs ++ ys) ++ ops
  have zero : c.ticks = 0 := by
    unfold Raw.beginAt at begin
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at begin
    obtain ⟨_,_,_,_,rfl⟩ := begin
    rfl
  have prefixRun : Raw.run Raw.machine p budget c (xs ++ ys) = (.running,u.ctrl) := by
    rw [Raw.splice,run]
    exact continued
  have result : Raw.run Raw.machine p enough c all = (.returned,last) := by
    unfold all
    rw [Raw.splice,Raw.continuedRun (b := budget) (d := enough) (by decide) rfl prefixRun]
    exact endAt.run
  refine ⟨c,all,begin,?_,endAt.ticks,result,?_,?_,?_⟩
  · simp [all,len,size,ops]
  · rw [← Raw.projects,result]; rfl
  · intro b depth large
    have steps : enough.steps ≤ b.steps := large
    rcases Raw.runEither (cur := Raw.machine) (p := p) (c := c) (xs := all) steps depth.symm with fail|same
    · rw [result] at fail; contradiction
    · exact same.symm.trans result
  · intro b depth small
    have steps : b.steps ≤ enough.steps := Nat.le_of_lt small
    rcases Raw.runEither (cur := Raw.machine) (p := p) (c := c) (xs := all) steps depth with fail|same
    · exact fail
    · have required := Raw.returnedBound (by rw [zero]; omega) (same.trans result)
      rw [endAt.ticks] at required
      omega

#print axioms execution
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
