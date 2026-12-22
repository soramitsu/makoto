import LoanCanonicalControls
import LoanFrameTyped

/-! Lift the decoded family and the production contracts to history,
schedule and slot guarantees. At each reachable prefix a changed slot
has both an in-range index and an executed block witnessing a write. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

namespace Frames
open Footprint

variable {p : Schema.Program} {s : Frame} {fn fuel size : Nat}
  {q post : Option Value → Frame → Prop} {f : Fragment}

def ChangedInside {S : Type} (m : Machine S) (view : S → Frame)
    (code : Code) (size : Nat) (s : S) :=
  ∀ o z, Control.Path (Control.tick m o) (.enter code [] s 0) z →
    ∀ i, view (state z) i ≠ view s i →
      0 < i ∧ i < size + 7 ∧
      Change view i (Control.tick m o) (.enter code [] s 0) z

theorem interval {S : Type} {m : Machine S} {view : S → Frame} {code : Code} {start : S}
    (law : FrameLaw m view code start)
    (ok : Bounded m view (extent size) code start) :
    ChangedInside m view code size start := by
  intro o z reached i different
  have same := (ok o z reached).2 i
  have lower : i ≠ 0 := fun e => different (same (Or.inl e))
  have upper : ¬ (extent size).slots.length ≤ i := fun h => different (same (Or.inr h))
  have len : (extent size).slots.length = 7 + size := by simp [extent,locals]; omega
  exact ⟨by omega,by omega,(law o z reached i).2 different⟩

structure Complete (p : Schema.Program) (fn fuel : Nat) (f : Fragment) (size : Nat)
    (s : Frame) (q : Option Value → Frame → Prop) : Prop where
  full : Guarded p fn fuel s q
  ordinary : ChangedInside (Structured.machine p) id (counter f) size s
  traced : ChangedInside (Traced.model p) Traced.State.frame (counter f) size ⟨s,[]⟩

theorem scope (slots : layout p fn = some (extent size)) (body : decode p fn fuel = some (counter f))
    (ok : Guarded p fn fuel s q) : Complete p fn fuel f size s q := by
  obtain ⟨code,read,_,plain,observed⟩ := ok.1.observed
  obtain ⟨l,b,declared,parsed,first,second⟩ := ok.2
  cases Option.some.inj (slots.symm.trans declared)
  cases Option.some.inj (body.symm.trans read)
  cases Option.some.inj (body.symm.trans parsed)
  exact ⟨ok,interval plain first,interval observed second⟩

/-- A postcondition proved in the ordinary machine for just one
schedule carries over to the common return under all schedules. -/
theorem strengthen {o : Nat → Choice} (coverage : Guarded p fn fuel s q)
    (extra : Good p fn fuel s post o) : Guarded p fn fuel s post := by
  obtain ⟨v,t,i,_,all⟩ := coverage.1.typed
  obtain ⟨_,a,u,k,_,result,_,⟨fromOrdinary,ran⟩,_⟩ := extra
  obtain ⟨fromTraced,same⟩ := (all.execution o).eval
  let n := max fromOrdinary fromTraced
  have h := (ran n (Nat.le_max_left _ _)).symm.trans (same n (Nat.le_max_right _ _)).2
  cases Option.some.inj h
  exact ⟨⟨⟨v,t,i,result,all⟩,coverage.1.observed⟩,coverage.2⟩

theorem family (link : Interface p) (slots : layout p fn = some (extent size))
    (space : width f ≤ size) (body : decode p fn fuel = some (counter f)) (rules : Rules)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Complete p fn fuel f size (argument n r.value) (contract n r.write.value) :=
  scope slots body (well_scoped link (valid slots space body rules fit r) rfl)

theorem every (f : Fragment) {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Complete (witness f) 9 (depth f+8) f (width f) (argument n r.value) (contract n r.write.value) :=
  family (services_ok f) (layout_ok f) (Nat.le_refl _) (Canonical.parsed f)
    (previous arithmetic) fit r

theorem released (read : Windows.CoreBytes.Projected Release.bytes Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (r : Steps.Input) :
    Complete p 9 16 Release.fragment 3 (argument n r.value)
      (Contracts.Ensured p 9 (argument n r.value) (contract n r.write.value)) := by
  cases Release.projected.unique read
  have safe := family Release.linked Release.layout (Nat.le_refl _) Release.parsed
    (Release.rules Release.live) fit r
  exact scope Release.layout Release.parsed
    (strengthen safe.full (Release.runs Release.projected fit r Traced.Order.plain))

#print axioms interval
#print axioms strengthen
#print axioms every
#print axioms released
end Frames
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
