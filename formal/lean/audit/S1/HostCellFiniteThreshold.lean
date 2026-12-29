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

structure ExecutionAt (cost length : Nat) (p : Schema.Program) (c : Ctrl) (xs : List Raw.Advice)
    (last : Ctrl) : Prop where
  start : Raw.beginAt Raw.machine p 10 = some c
  steps : xs.length = length
  ticks : last.ticks = cost
  ran : Raw.run Raw.machine p ⟨cost,3⟩ c xs = (.returned,last)
  source : Raw.run Raw.source p ⟨cost,3⟩ (Raw.erase Raw.machine c) xs =
    (.returned,Raw.erase Raw.machine last)
  sufficient : ∀ b : Raw.Budget, b.depth = 3 → cost ≤ b.steps →
    Raw.run Raw.machine p b c xs = (.returned,last)
  needed : ∀ b : Raw.Budget, b.depth = 3 → b.steps < cost →
    (Raw.run Raw.machine p b c xs).1 = .abort .steps

abbrev Execution := ExecutionAt 132 167

theorem resultAt {cost length : Nat} {c : Ctrl} {xs : List Raw.Advice}
    (begin : Raw.beginAt Raw.machine p 10 = some c) (len : xs.length = length)
    (ticks : last.ticks = cost)
    (result : Raw.run Raw.machine p ⟨cost,3⟩ c xs = (.returned,last)) :
    ExecutionAt cost length p c xs last := by
  have zero : c.ticks = 0 := by
    unfold Raw.beginAt at begin
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at begin
    obtain ⟨_,_,_,_,rfl⟩ := begin
    rfl
  refine ⟨begin,len,ticks,result,?_,?_,?_⟩
  · rw [← Raw.projects,result]; rfl
  · intro b depth large
    have steps : (⟨cost,3⟩ : Raw.Budget).steps ≤ b.steps := large
    rcases Raw.runEither (cur := Raw.machine) (p := p) (c := c) (xs := xs) steps depth.symm with fail|same
    · rw [result] at fail; contradiction
    · exact same.symm.trans result
  · intro b depth small
    have steps : b.steps ≤ (⟨cost,3⟩ : Raw.Budget).steps := Nat.le_of_lt small
    rcases Raw.runEither (cur := Raw.machine) (p := p) (c := c) (xs := xs) steps depth with fail|same
    · exact fail
    · have required := Raw.returnedBound (by rw [zero]; omega) (same.trans result)
      rw [ticks] at required
      omega

theorem execution (cert : Detach.Checked p f s z child g)
    (cut : Detach.Cutoff p f g 1 a u) (straight : Detach.tailSites a = [])
    (endAt : Ended p f u last) : ∃ c xs, Execution p c xs last := by
  obtain ⟨c,xs,begin,len,run⟩ := Trace.toSpawn cert.spawn
  obtain ⟨ys,size,continued⟩ := afterGrant cert cut
  rw [straight] at size
  let all := (xs ++ ys) ++ ops
  have prefixRun : Raw.run Raw.machine p budget c (xs ++ ys) = (.running,u.ctrl) := by
    rw [Raw.splice,run]
    exact continued
  have result : Raw.run Raw.machine p enough c all = (.returned,last) := by
    unfold all
    rw [Raw.splice,Raw.continuedRun (b := budget) (d := enough) (by decide) rfl prefixRun]
    exact endAt.run
  exact ⟨c,all,resultAt begin (by simp [all,len,size,ops]) endAt.ticks result⟩

#print axioms resultAt
#print axioms execution
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Ending
