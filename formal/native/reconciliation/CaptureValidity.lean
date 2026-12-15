import CaptureReceipt
import Totals
import Timed

/-!
Validation before the first counter increment in PeriodTotals::record.
The Rust class mapping merges the two payment errors into status 3.
Any invalid receipt fails before arithmetic on the accumulated ledger.
A valid receipt can still fail for lack of accounting headroom.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Equality in the naturals includes successful checked addition. -/
def conserved (r : Receipt) : Prop :=
  r.collected.toNat + r.waived.toNat = r.scheduled.toNat

def coordinates (r : Receipt) : Prop :=
  match r.kind with
  | .maintenance =>
    r.hash.isSome = false ∧ r.assessment.isSome = false ∧
    r.count = 0 ∧ r.effective.isSome = true
  | .payment =>
    match r.assessment with
    | none => False
    | some a =>
      r.hash.isSome = true ∧ r.effective.isSome = false ∧
      r.waived = 0 ∧ r.count ≠ 0 ∧
      a.account = r.account ∧ a.month = r.month ∧ a.revision = r.revision ∧
      a.qualifying = r.count ∧ a.fee = r.collected

def valid (r : Receipt) : Prop := conserved r ∧ coordinates r

instance (r : Receipt) : Decidable (conserved r) := by unfold conserved; infer_instance
instance (r : Receipt) : Decidable (coordinates r) := by
  unfold coordinates
  cases r.kind <;> cases r.assessment <;> infer_instance

instance (r : Receipt) : Decidable (valid r) := by unfold valid; infer_instance

def status (r : Receipt) : Nat :=
  if conserved r then
    if coordinates r then 0 else match r.kind with
      | .maintenance => 2
      | .payment => 3
  else 1

private theorem flags : ∀ (h a e b : Bool),
    let f := BitVec.ofNat 8 (h.toNat + 2 * a.toNat + 4 * e.toNat + 8 * b.toNat)
    (maintenanceFlags f ↔ h = false ∧ a = false ∧ e = true) ∧
    (paymentFlags f ↔ h = true ∧ a = true ∧ e = false ∧ b = true) := by decide

private theorem maintenanceEq (r : Receipt) (kind : r.kind = .maintenance) :
    (maintenanceFlags (project r).f ∧ (project r).n = 0) ↔ coordinates r := by
  simp only [project, fun h a e b => (flags h a e b).1, coordinates, kind]
  exact ⟨fun ⟨⟨h,a,e⟩,n⟩ => ⟨h,a,n,e⟩, fun ⟨h,a,n,e⟩ => ⟨⟨h,a,e⟩,n⟩⟩

private theorem paymentEq (r : Receipt) (kind : r.kind = .payment) :
    (paymentFlags (project r).f ∧ (project r).w = 0 ∧ (project r).n ≠ 0 ∧
      (project r).ac = (project r).n ∧ (project r).af = (project r).c) ↔ coordinates r := by
  simp only [project, fun h a e b => (flags h a e b).2, coordinates, kind]
  cases r.assessment with
  | none => simp
  | some a =>
    simp only [Option.isSome_some, Option.map_some, Option.getD_some, decide_eq_true_eq,
      true_and]
    exact ⟨fun ⟨⟨h,e,ac,mo,rev⟩,w,n,c,f⟩ => ⟨h,e,w,n,ac,mo,rev,c,f⟩,
      fun ⟨h,e,w,n,ac,mo,rev,c,f⟩ => ⟨⟨h,e,ac,mo,rev⟩,w,n,c,f⟩⟩

private theorem checked (r : Receipt) :
    ((project r).c.toNat + (project r).w.toNat < 2^64 ∧
      (project r).w + (project r).c = (project r).s) ↔ conserved r := by
  change (r.collected.toNat + r.waived.toNat < 2^64 ∧ r.waived + r.collected = r.scheduled) ↔ _
  unfold conserved
  rw [BitVec.toNat_eq, BitVec.toNat_add, Nat.add_comm r.waived.toNat]
  constructor
  · rintro ⟨bound, total⟩
    rwa [Nat.mod_eq_of_lt bound] at total
  · intro eq
    have bound := eq.symm ▸ r.scheduled.isLt
    exact ⟨bound, (Nat.mod_eq_of_lt bound).trans eq⟩

theorem validEq (r : Receipt) : (project r).valid ↔ valid r := by
  rw [Row.valid, valid]
  cases kind : r.kind with
  | maintenance =>
    have k : (project r).k = 0 := by simp [project, kind]
    simp only [k, maintenanceEq r kind, show (0 : BitVec 8) ≠ 1 by decide,
      false_and, true_and, or_false]
    rfl
  | payment =>
    have k : (project r).k = 1 := by simp [project, kind]
    simp only [k, paymentEq r kind, show (1 : BitVec 8) ≠ 0 by decide,
      false_and, true_and, false_or]
    rfl

theorem refusal (t : Totals) (r : Receipt) (bad : ¬ valid r) :
    step t (project r) = (t, status r) ∧ 1 ≤ status r ∧ status r ≤ 3 := by
  unfold step status
  by_cases sum : conserved r
  · have wrong : ¬ coordinates r := fun h => bad ⟨sum,h⟩
    rw [if_pos ((checked r).mpr sum), if_pos sum, if_neg wrong]
    cases kind : r.kind with
    | maintenance =>
      have k : (project r).k = 0 := by simp [project, kind]
      rw [if_pos k, if_neg (mt (maintenanceEq r kind).mp wrong)]
      exact ⟨rfl, by decide, by decide⟩
    | payment =>
      have k : (project r).k = 1 := by simp [project, kind]
      have ne : (project r).k ≠ 0 := by rw [k]; decide
      rw [if_neg ne, if_pos k, if_neg (mt (paymentEq r kind).mp wrong)]
      exact ⟨rfl, by decide, by decide⟩
  · rw [if_neg (mt (checked r).mp sum), if_neg sum]
    exact ⟨rfl, by decide, by decide⟩

theorem fromZero (r : Receipt) : (step blank (project r)).2 = status r := by
  by_cases h : valid r
  · obtain ⟨sum, coords⟩ := h
    rw [step, if_pos ((checked r).mpr sum), status, if_pos sum, if_pos coords]
    have room : ∀ v, fits 0 0 v := fun _ => Or.inr (by decide)
    cases kind : r.kind with
    | maintenance =>
      have k : (project r).k = 0 := by simp [project, kind]
      rw [if_pos k, if_pos ((maintenanceEq r kind).mpr coords)]
      have fitsAll : fits blank.sh blank.sl (project r).s ∧
          fits blank.ch blank.cl (project r).c ∧ fits blank.wh blank.wl (project r).w :=
        ⟨room _, room _, room _⟩
      rw [if_neg (show blank.m ≠ top by decide), if_pos fitsAll]
    | payment =>
      have k : (project r).k = 1 := by simp [project, kind]
      have ne : (project r).k ≠ 0 := by rw [k]; decide
      rw [if_neg ne, if_pos k, if_pos ((paymentEq r kind).mpr coords)]
      have fitsAll : fits blank.qh blank.ql (project r).n ∧ fits blank.ph blank.pl (project r).c :=
        ⟨room _, room _⟩
      rw [if_neg (show blank.p ≠ top by decide), if_pos fitsAll]
  · rw [(refusal blank r h).1]

#print axioms validEq
#print axioms refusal
#print axioms fromZero
end NiuePay.A64.Deferred.Capture
