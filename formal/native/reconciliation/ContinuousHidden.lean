import ContinuousRetail
import HiddenState

/-! Transfer the uninterrupted retail check across variations in the
initial hidden cells. Only the reference run supplies monitor records.
The decoder must describe every hidden dependency faithfully and the
dependency test must cover the whole reference history. No alternate
execution, successful result or checkpoint matches are assumed. -/
namespace NiuePay.ContinuousHidden
open SegmentReplay (Addr Machine run runAdd)
open SegmentRetail (Bytes offset onStack onResult point)
open HiddenState (Decoder Store Faithful Profile history Clean noninterference)
open ContinuousRetail (Trace Writes Observed)
open RetailColumns (Input Joined atStep)
open RetailPrefixes (Agrees Sums)
open RetailResult (result)
open Batch (Row)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {S : Type} {m : Machine S} {d : Decoder S} {pin : Store} {s a t : S}
variable {store : Nat → Addr → Prop} {fixed : Bytes} {rs : List Row}

/-- Successful completion excludes any earlier fault. This rules out
using the default in atStep, which would silently return the entry. -/
theorem actual {i n : Nat} (ok : run m n s = some t) (hi : i ≤ n) :
    run m i s = some (atStep m s i) := by
  cases r : run m i s with
  | none =>
    have fail := SegmentReplay.fault r (n-i)
    rw [Nat.add_sub_of_le hi, ok] at fail
    cases fail
  | some u => rw [atStep,r,Option.getD_some]

/-- All alternate steps succeed and preserve the profile. The alternate
full machine states may still contain different private data. -/
structure Agreement (m : Machine S) (d : Decoder S) (s a : S) : Prop where
  actions : history m d (offset 33) s = history m d (offset 33) a
  reference : Trace m s (atStep m s)
  alternate : Trace m a (atStep m a)
  views : ∀ i, i ≤ offset 33 → m.view (atStep m s i) = m.view (atStep m a i)

private theorem trajectory
    (reached : ∀ i, i ≤ offset 33 → run m i s = some (atStep m s i))
    (allowed : ∀ i, i ≤ offset 33 → m.allowed (atStep m s i)) :
    Trace m s (atStep m s) := by
  refine ⟨rfl,allowed,?_⟩
  intro i hi
  have next := reached (i+1) hi
  rw [runAdd, reached i (Nat.le_of_lt hi), Option.bind_some, run] at next
  cases h : m.step (atStep m s i) with
  | none => rw [h] at next; cases next
  | some b => rw [h] at next; exact next

theorem agreement (faithful : Faithful m d) (profile : Profile m d pin)
    (ready : m.allowed s) (other : m.allowed a) (same : m.view s = m.view a)
    (clean : Clean (history m d (offset 33) s)) (ok : run m (offset 33) s = some t) :
    Agreement m d s a := by
  obtain ⟨eq,seen⟩ := noninterference faithful profile ready other same clean
  have hit (i : Nat) (hi : i ≤ offset 33) :
      run m i a = some (atStep m a i) ∧ m.view (atStep m s i) = m.view (atStep m a i) := by
    have e := (seen i hi).1
    rw [actual ok hi,Option.map_some] at e
    obtain ⟨u,h,visible⟩ := Option.map_eq_some_iff.mp e.symm
    have reached : atStep m a i = u := by rw [atStep,h,Option.getD_some]
    rw [reached]
    exact ⟨h,visible.symm⟩
  refine ⟨eq, trajectory (fun _ hi => actual ok hi) ?_,
    trajectory (fun i hi => (hit i hi).1) ?_, fun i hi => (hit i hi).2⟩
  · exact fun _ hi =>
      HiddenState.admissible faithful profile ready clean.2 hi (actual ok hi)
  · exact fun i hi => (seen i hi).2 _ (hit i hi).1

theorem observations (agree : Agreement m d s a) (seen : Observed m (atStep m s) fixed) :
    Observed m (atStep m a) fixed := by
  intro i hi
  rw [← agree.views _ (ContinuousRetail.offsets.2.2.2 ⟨i,Nat.lt_succ_of_le hi⟩)]
  exact seen i hi

/-- The reference write set bounds all *changes* in visible memory in
the alternative. No inference is made about idempotent stores. -/
theorem changes (agree : Agreement m d s a) (log : Writes m (atStep m s) store) :
    Writes m (atStep m a) store := by
  refine ⟨?_,log.permitted⟩
  intro i hi addr changed
  apply log.covers i hi addr
  rw [agree.views _ hi, agree.views _ (Nat.le_of_lt hi)]
  exact changed

theorem inputs (agree : Agreement m d s a) (log : Writes m (atStep m s) store)
    (img : Input (m.view s).mem rs) {i : Nat} (hi : i ≤ offset 33) :
    Input (m.view (atStep m a i)).mem rs := by
  rw [← agree.views _ hi]
  exact ContinuousRetail.inputs agree.reference log img hi

theorem unpublished (agree : Agreement m d s a) (log : Writes m (atStep m s) store)
    {i : Nat} (hi : i ≤ 20069945) (addr : Addr) (hit : onResult addr) :
    (m.view (atStep m a i)).mem addr = (m.view s).mem addr := by
  rw [← agree.views _ (by rw [ContinuousRetail.offsets.2.2.1]; omega)]
  exact ContinuousRetail.unpublished agree.reference log hi addr hit

/-- For every allowed entry with the same visible bytes and registers,
the 16 calls, all source prefix outcomes and all 96 result bytes agree.
Only the reference execution is supplied. The complete hidden history
and fidelity of the step decoder are still external obligations. -/
theorem retail (faithful : Faithful m d) (profile : Profile m d pin)
    (ready : m.allowed s) (clean : Clean (history m d 20069979 s))
    (ok : run m 20069979 s = some t)
    (img : Input (m.view s).mem rs) (good : ∀ r ∈ rs, r.valid)
    (sums : Sums rs) (entry : m.view s = point fixed 0)
    (log : Writes m (atStep m s) store) (seen : Observed m (atStep m s) fixed)
    (other : m.allowed a) (same : m.view s = m.view a) :
    Agreement m d s a ∧ Joined m a fixed rs ∧
    (∀ k, k < 16 → ∃ xs ys rest,
      BlockedChain.partition rs = xs ++ ys :: rest ∧ xs.length = k ∧ Agrees m a xs ys) ∧
    (m.view a).pc = 0x100177628 ∧
    ∃ b, run m 20069979 a = some b ∧ m.allowed b ∧ m.view b = m.view t ∧
      m.view b = point fixed 33 ∧ (m.view b).pc = 0x340000000 ∧
      (m.view b).sp = 0x30ffff5b0 ∧
      (∀ addr, onResult addr → (m.view b).mem addr = some (RetailResult.byteAt
        (BlockedChain.publish (result rs).outcome.totals) (addr.toNat-0x330000fa0))) ∧
      ∀ addr, ¬onStack addr → ¬onResult addr →
        (m.view b).mem addr = (m.view a).mem addr := by
  have matched := agreement faithful profile ready other same
    (by rw [ContinuousRetail.offsets.2.2.1]; exact clean)
    (t := t) (by rw [ContinuousRetail.offsets.2.2.1]; exact ok)
  have alt : Input (m.view a).mem rs := by rw [← same]; exact img
  obtain ⟨joined,calls,pc,b,ran,valid,rest⟩ := ContinuousRetail.retail alt good sums
    (same.symm.trans entry) matched.alternate (changes matched log) (observations matched seen)
  refine ⟨matched,joined,calls,pc,b,ran,valid,?_,rest⟩
  have last := matched.views _ (Nat.le_refl (offset 33))
  rw [ContinuousRetail.offsets.2.2.1,atStep,atStep,ran,ok,Option.getD_some,Option.getD_some] at last
  exact last.symm

#print axioms actual
#print axioms agreement
#print axioms observations
#print axioms changes
#print axioms inputs
#print axioms unpublished
#print axioms retail
end NiuePay.ContinuousHidden
