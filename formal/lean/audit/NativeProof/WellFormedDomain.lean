import audit.NativeProof.WellFormedSource
import audit.NativeProof.CoreTypeDomain

namespace NativeProof.WellFormedDomain
open WellFormedTypes WellFormedSource

private def width : Word → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 | .usize => 64

private def signed : Word → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

def represents (w : Word) (n : Int) : Prop :=
  ∃ x : BitVec (width w), (if signed w then x.toInt else (x.toNat : Int)) = n

private theorem exact_bounds (w : Word) : bounds w =
    if signed w then (-(2^(width w-1) : Int), (2^(width w-1) : Int) - 1)
    else (0, (2^width w : Nat) - (1 : Int)) := by cases w <;> decide +kernel

theorem machine (w : Word) (n : Int) : (bounds w).1 ≤ n ∧ n ≤ (bounds w).2 ↔ represents w n := by
  rw [exact_bounds]
  have pos : 0 < width w := by cases w <;> decide +kernel
  cases s : signed w <;> simp only [s,Bool.false_eq_true,↓reduceIte,represents] <;>
    first | exact CoreTypeDomain.unsigned _ _ | exact CoreTypeDomain.signed _ pos _

private def sliceLimit {α} : Shape α → Nat
  | .machine .u8 => 67108864
  | _ => 65535

/-- Independent value interpretation. Array and slice elements range over
actual stored list members. Option predicates apply only to present payloads. -/
def valid : {α : Type} → Shape α → α → Prop
  | _, .unrestricted _, _ => True
  | _, .natural, n => ∃ k : Nat, n = (k : Int)
  | _, .machine w, n => represents w n
  | _, .refined base p, x => valid base x ∧ p x
  | _, @Shape.array _ _ el n, xs => xs.length = n ∧ ∀ x ∈ xs, valid el x
  | _, @Shape.slice _ _ el, xs => xs.length ≤ sliceLimit el ∧ ∀ x ∈ xs, valid el x
  | _, @Shape.seq _ _ el, xs => ∀ x ∈ xs, valid el x
  | _, .option el, x => match x with | none => True | some y => valid el y
  | _, .field project el rest, x => valid el (project x) ∧ valid rest x

private theorem limit_agrees (t : Shape α) :
    (if isWord t .u8 then 67108864 else 65535) = sliceLimit t := by
  cases t <;> try rfl
  next w => cases w <;> rfl

/-- For arbitrary nesting and resolved declarations, the generated implicit
predicate holds exactly for values in the source domain. A record supplies its
ordered field projections, and a refinement supplies its resolved predicate. -/
theorem domain (t : Shape α) (x : α) : implicitDomain t x ↔ valid t x := by
  induction t with
  | unrestricted => rfl
  | natural =>
    change 0 ≤ x ↔ ∃ k : Nat, x = (k : Int)
    exact ⟨fun h => ⟨x.toNat,(Int.toNat_of_nonneg h).symm⟩, fun ⟨k,e⟩ => e ▸ Int.natCast_nonneg k⟩
  | machine w => exact machine w x
  | refined el p ih => exact and_congr_left (fun _ => ih x)
  | array el n ih =>
    exact (CoreTypeDomain.fixed_array x n _).trans (and_congr_right (fun _ => forall_congr' fun z => forall_congr' fun _ => ih z))
  | slice el ih =>
    unfold implicitDomain valid
    rw [limit_agrees]
    exact (CoreTypeDomain.slice x _ _).trans (and_congr_right (fun _ => forall_congr' fun z => forall_congr' fun _ => ih z))
  | seq el ih => exact (CoreTypeDomain.sequence x _).trans (forall_congr' fun z => forall_congr' fun _ => ih z)
  | option el ih =>
    refine (CoreTypeDomain.option x _).trans ?_
    cases x with | none => rfl | some y => exact ih y
  | field project el rest hi hr => exact and_congr (hi (project x)) (hr x)

end NativeProof.WellFormedDomain
