import CaptureValidity

/-!
The thirteen receipt edits in the pinned Rust self-check. Additions
and subtractions use 64-bit release arithmetic, including increments
of the qualifying count and billing month. A Rust build with overflow
checks can stop on those increments instead.

Two payment edits assign constants. They have no effect when the
original account is 8 or the original revision is 2, respectively.
The benchmark uses account 7 and revision 1.
-/
namespace NiuePay.A64.Deferred.Capture.Defects
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def edit (r : Receipt) (i : Nat) : Receipt :=
  let pay := match r.kind with | .payment => true | .maintenance => false
  match i with
  | 0 => {r with scheduled := r.scheduled + 1}
  | 1 => {r with collected := r.collected + 1}
  | 2 => {r with waived := r.waived + 1}
  | 3 => {r with hash := if pay then none else some 0x0101010101010101010101010101010101010101010101010101010101010101}
  | 4 => {r with effective := if pay then some 5 else none}
  | 5 => {r with count := if pay then 0 else 1}
  | 6 => if pay then {r with assessment := none} else {r with scheduled := r.scheduled - 1}
  | 7 => {r with assessment := some (match r.assessment with
      | some a => {a with qualifying := a.qualifying + 1}
      | none => ⟨7, 1793530800000, 1, 0, 0⟩)}
  | 8 => match r.assessment with
    | some a => {r with assessment := some {a with fee := a.fee ^^^ 1}}
    | none => {r with count := r.count + 1}
  | 9 => match r.assessment with
    | some a => {r with assessment := some {a with account := 8}}
    | none => {r with hash := some 0x0202020202020202020202020202020202020202020202020202020202020202}
  | 10 => match r.assessment with
    | some a => {r with assessment := some {a with revision := 2}}
    | none => {r with effective := none}
  | 11 => {r with kind := if pay then .maintenance else .payment}
  | _ => match r.assessment with
    | some a => {r with assessment := some {a with month := a.month + 1}}
    | none => {r with count := top}

def corrupt (r : Receipt) (d : Word) := edit r (d.toNat % 13)

/-- Class 6 changes the scheduled amount on maintenance receipts.
Class 11 switches kinds, so refusal uses the new kind's code. -/
def expected (r : Receipt) (d : Word) : Nat :=
  let i := d.toNat % 13
  if i < 3 then 1 else
    match r.kind with
    | .maintenance => if i = 6 then 1 else if i = 11 then 3 else 2
    | .payment =>
      if i = 11 then 2 else
      if i = 9 ∧ 8 = r.account ∨ i = 10 ∧ 2 = r.revision then 0 else 3

private theorem classes (d : Word) :
    let i := d.toNat % 13
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
    i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by
  dsimp
  omega

private theorem toggle (x : Word) : x ^^^ 1 ≠ x := by
  intro e
  have h := congrArg (fun a => x ^^^ a) e
  change x ^^^ (x ^^^ 1) = x ^^^ x at h
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h
  exact (by decide : (1 : Word) ≠ 0) h

private theorem increased (x : Word) : (x + 1).toNat ≠ x.toNat :=
  fun h => (by decide : (1 : Word) ≠ 0)
    (BitVec.add_right_eq_self.mp (BitVec.eq_of_toNat_eq h))

theorem outcome (r : Receipt) (d : Word) (h : valid r) :
    status (corrupt r d) = expected r d := by
  obtain ⟨sum, coords⟩ := h
  unfold conserved at sum
  have scheduled : r.collected.toNat + r.waived.toNat ≠ (r.scheduled + 1).toNat :=
    fun eq => increased _ (eq.symm.trans sum)
  have collected : (r.collected + 1).toNat + r.waived.toNat ≠ r.scheduled.toNat :=
    fun eq => increased _ (Nat.add_right_cancel (eq.trans sum.symm))
  have waived : r.collected.toNat + (r.waived + 1).toNat ≠ r.scheduled.toNat :=
    fun eq => increased _ (Nat.add_left_cancel (eq.trans sum.symm))
  have reduced : r.collected.toNat + r.waived.toNat ≠ (r.scheduled - 1).toNat := by
    intro eq
    have same := BitVec.eq_of_toNat_eq (eq.symm.trans sum)
    have e := BitVec.sub_add_cancel r.scheduled 1
    rw [same] at e
    exact increased _ (congrArg BitVec.toNat e)
  unfold corrupt expected
  cases k : r.kind with
  | maintenance =>
    simp only [coordinates, k] at coords
    obtain ⟨_, noAssessment, isZero, _⟩ := coords
    have absent : r.assessment = Option.none := by
      cases ha : r.assessment <;> simp [ha] at noAssessment ⊢
    rcases classes d with e | e | e | e | e | e | e | e | e | e | e | e | e <;>
      simp only [e, edit, k, status, conserved, absent, Bool.false_eq_true, if_false,
        if_pos sum, if_neg scheduled, if_neg collected, if_neg waived, if_neg reduced] <;>
      simp [coordinates, isZero, top]
  | payment =>
    simp only [coordinates, k] at coords
    cases a : r.assessment with
    | none => simp [a] at coords
    | some x =>
      simp only [a] at coords
      obtain ⟨hash, time, paid, count, account, month, revision, n, fee⟩ := coords
      rcases classes d with e | e | e | e | e | e | e | e | e | e | e | e | e <;>
        simp only [e, edit, k, status, conserved, a, if_true,
          if_pos sum, if_neg scheduled, if_neg collected, if_neg waived] <;>
        simp [coordinates, hash, time, paid, show r.count ≠ 0#64 from count,
          account, month, revision, n, fee]
      exact toggle _

theorem invalid (r : Receipt) (d : Word) (h : valid r)
    (account : r.account = 7) (revision : r.revision = 1) : ¬ valid (corrupt r d) := by
  rintro ⟨sum, coords⟩
  have impossible := outcome r d h
  rw [status, if_pos sum, if_pos coords] at impossible
  unfold expected at impossible
  cases k : r.kind <;> simp [k, account, revision] at impossible <;>
    (repeat' split at impossible) <;> contradiction

theorem unchanged (t : Totals) (r : Receipt) (d : Word) (h : valid r)
    (account : r.account = 7) (revision : r.revision = 1) :
    step t (project (corrupt r d)) = (t, expected r d) := by
  rw [(refusal t _ (invalid r d h account revision)).1, outcome r d h]

#print axioms outcome
#print axioms invalid
#print axioms unchanged
end NiuePay.A64.Deferred.Capture.Defects
