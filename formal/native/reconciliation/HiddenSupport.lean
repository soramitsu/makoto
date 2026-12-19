import HiddenRegisters

/-!
Specialize the register support proof to the pinned model.

The unfiltered theorem makes no instruction-selection assumption. The
smaller support also needs a proof that each reference fetch is one of the
listed (address, instruction) pairs, and that the decoder on those inputs
is bounded by the restricted closure. An alternative execution need not
supply a matching trace. Its fetches are derived from the visible-state
equalities.

The lexical analysis and coverage of aliases, implicit state, and external
runtime calls remain outside Lean. The generated lists alone cannot prove
the unary semantics and decoder bounds used below.
-/
namespace NiuePay.HiddenSupport
open SegmentReplay HiddenState
open HiddenRegisters (count mask maskAll support supportAll sites)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048

theorem inventory : count = 1391 ∧ HiddenRegisters.registers.length = count ∧
    sites.length = 971 ∧ mask &&& maskAll = mask ∧ maskAll < 2^count := by decide

theorem totals :
    supportAll.length = 1353 ∧ HiddenRegisters.excludedAll.length = 38 ∧
    support.length = 530 ∧ HiddenRegisters.excluded.length = 861 := by decide

theorem subset {i : Nat} (used : i ∈ support) : i ∈ supportAll := by
  obtain ⟨mem,bit⟩ := List.mem_filter.mp used
  have common := congrArg (fun v => Nat.testBit v i) inventory.2.2.2.1
  simp only [Nat.testBit_and,bit,Bool.true_and] at common
  exact List.mem_filter.mpr ⟨mem,common⟩

theorem omittedSubset {i : Nat} (h : i ∈ HiddenRegisters.excludedAll) :
    i ∈ HiddenRegisters.excluded := by
  have hi := List.mem_range.mp (List.mem_filter.mp h).1
  have bad : i ∉ supported count mask := fun hit => disjoint (subset hit) h
  rw [(partition (mask := mask) hi).1] at bad
  exact (partition (mask := mask) hi).2.mpr (Bool.eq_false_iff.mpr bad)

/-- The finite check uses only adjacent addresses. -/
def ordered : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | prev, (pc,w)::xs =>
    decide (prev < pc ∧ pc % 4 = 0 ∧ pc < 2^64 ∧ w < 2^32) && ordered pc xs

theorem layout : ordered 0 sites = true := by decide

private theorem order {prev : Nat} {xs : List (Nat × Nat)} (h : ordered prev xs = true) :
    (∀ x ∈ xs, prev < x.1) ∧ xs.Pairwise (fun a b => a.1 < b.1) := by
  induction xs generalizing prev with
  | nil => exact ⟨by simp, List.Pairwise.nil⟩
  | cons x xs ih =>
    obtain ⟨pc,w⟩ := x
    obtain ⟨check,next⟩ := Bool.and_eq_true_iff.mp h
    have lt : prev < pc := (of_decide_eq_true check).1
    have rest := ih next
    refine ⟨?_,List.pairwise_cons.mpr rest⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | more
    · exact lt
    · exact Nat.lt_trans lt (rest.1 y more)

theorem unique : sites.Pairwise (fun a b => a.1 < b.1) := (order layout).2

def fetch (v : View) : Option Nat := do
  let a ← v.mem v.pc
  let b ← v.mem (v.pc + 1)
  let c ← v.mem (v.pc + 2)
  let d ← v.mem (v.pc + 3)
  return a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat

def selected (v : View) : Prop :=
  ∃ w, fetch v = some w ∧ (v.pc.toNat,w) ∈ sites

variable {S : Type} {m : Machine S} {d : Decoder S} {s a : S} {n : Nat}

/-- The exclusions concern actual machine registers, modelled by the
cells with the generated IDs. The comparison includes every visible
byte and all faults. No condition is imposed on the two initial contents
of any excluded register. -/
structure Independent (m : Machine S) (d : Decoder S) (s a : S) (n : Nat)
    (ids : List Nat) : Prop where
  accesses : history m d n s = history m d n a
  steps : ∀ i, i ≤ n → (run m i s).map m.view = (run m i a).map m.view
  first : ∀ i, i ≤ n → ∀ u, run m i s = some u → Agree (omitted ids) (d.cells u) (d.cells s)
  second : ∀ i, i ≤ n → ∀ u, run m i a = some u → Agree (omitted ids) (d.cells u) (d.cells a)

private theorem bound {domain : View → Prop} {bits : Nat}
    (faithful : Faithful m d) (dispatch : Dispatch d count bits domain)
    (paths : Visits m s n domain) (same : m.view s = m.view a)
    (change : VaryOnly (excluded count bits) (d.cells s) (d.cells a)) :
    Independent m d s a n (excluded count bits) ∧ Visits m a n domain := by
  have closed := scope dispatch paths
  obtain ⟨logs,runs⟩ := registers faithful same closed change
  have other : InScope count bits (history m d n a) := logs ▸ closed
  refine ⟨⟨logs,runs,fun _ hi _ => unmodified faithful closed hi,
    fun _ hi _ => unmodified faithful other hi⟩,?_⟩
  intro i hi u reached
  have eq := runs i (Nat.le_of_lt hi)
  rw [reached,Option.map_some] at eq
  cases hit : run m i s with
  | none => rw [hit] at eq; cases eq
  | some v =>
    rw [hit,Option.map_some] at eq
    rw [← Option.some.inj eq]
    exact paths i hi v hit

theorem unfiltered (faithful : Faithful m d)
    (dispatch : Dispatch d count maskAll (fun _ => True)) (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excludedAll (d.cells s) (d.cells a)) (length : Nat) :
    Independent m d s a length HiddenRegisters.excludedAll :=
  (bound faithful dispatch (fun _ _ _ _ => trivial) same change).1

theorem restricted (faithful : Faithful m d) (dispatch : Dispatch d count mask selected)
    (paths : Visits m s n selected) (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) :
    Independent m d s a n HiddenRegisters.excluded ∧ Visits m a n selected :=
  bound faithful dispatch paths same change

/-- A change confined to excluded registers cannot alter a successful
retail publication under the restricted support hypothesis. -/
theorem publication {fixed : SegmentRetail.Bytes} {t : S} (faithful : Faithful m d)
    (dispatch : Dispatch d count mask selected) (paths : Visits m s 20069979 selected)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a))
    (reference : run m 20069979 s = some t) (final : m.view t = SegmentRetail.point fixed 33) :
    ∃ b, run m 20069979 a = some b ∧ m.view b = m.view t ∧
      ∀ p, SegmentRetail.onResult p → (m.view b).mem p =
        some (SegmentRetail.octet SegmentRetail.output (p.toNat-0x330000fa0)) := by
  have result := restricted faithful dispatch paths same change
  have eq := result.1.steps _ (Nat.le_refl _)
  rw [reference,Option.map_some] at eq
  cases hit : run m 20069979 a with
  | none => rw [hit] at eq; cases eq
  | some b =>
    rw [hit,Option.map_some] at eq
    have done := (Option.some.inj eq).symm
    refine ⟨b,rfl,done,?_⟩
    rw [done,final]
    exact SegmentRetail.published fixed

#print axioms inventory
#print axioms totals
#print axioms subset
#print axioms omittedSubset
#print axioms layout
#print axioms unique
#print axioms unfiltered
#print axioms restricted
#print axioms publication
end NiuePay.HiddenSupport
