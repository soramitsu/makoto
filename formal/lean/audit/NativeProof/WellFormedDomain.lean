import audit.NativeProof.WellFormedSource
import audit.NativeProof.CoreTypeDomain

namespace NativeProof.WellFormedDomain
open WellFormedTypes WellFormedSource

private def width : Word → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 | .usize => 64
  | .u128 | .i128 => 128

private def signed : Word → Bool
  | .i8 | .i16 | .i32 | .i64 | .i128 => true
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

private def sliceLimit {α} : Bool → Shape α → Nat
  | true, _ => 2^64 - 1
  | false, .machine .u8 => 67108864
  | false, _ => 65535

/-- Independent value interpretation for a given slice mode. Elements range
over actual list members, and only the active variant contributes payloads. -/
def valid (wide : Bool) : {α : Type} → Shape α → α → Prop
  | _, .unrestricted _, _ => True
  | _, .natural, n => ∃ k : Nat, n = (k : Int)
  | _, .machine w, n => represents w n
  | _, .refined base p, x => valid wide base x ∧ p x
  | _, @Shape.array _ _ el n, xs => xs.length = n ∧ ∀ x ∈ xs, valid wide el x
  | _, @Shape.slice _ _ el, xs => xs.length ≤ sliceLimit wide el ∧ ∀ x ∈ xs, valid wide el x
  | _, @Shape.seq _ _ el, xs => ∀ x ∈ xs, valid wide el x
  | _, .map key value, m => Makoto.V2.Set.finite (Makoto.V2.Map.dom m) ∧
      ∀ k v, m k = some v → valid wide key k ∧ valid wide value v
  | _, .set el, s => Makoto.V2.Set.finite s ∧ ∀ x, s x = true → valid wide el x
  | _, .option el, x => match x with | none => True | some y => valid wide el y
  | _, .field project el rest, x => valid wide el (project x) ∧ valid wide rest x
  | _, .erased el, x => valid wide el x
  | _, @Shape.vector _ _ el, v =>
      (v.elems.length : Int) ≤ v.cap ∧ v.cap ≤ 2^64 - 1 ∧ ∀ x ∈ v.elems, valid wide el x
  | _, .payload active project el rest, x =>
      (if active x then valid wide el (project x) else True) ∧ valid wide rest x

private theorem limit_agrees (wide : Bool) (t : Shape α) :
    (if wide then 18446744073709551615 else if isWord t .u8 then 67108864 else 65535) =
      sliceLimit wide t := by
  cases wide
  case true => rfl
  cases t <;> try rfl
  next w => cases w <;> rfl

/-- For arbitrary nesting and resolved declarations, the generated implicit
predicate holds exactly for values in the source domain. A record supplies its
ordered field projections, and a refinement supplies its resolved predicate. -/
theorem domain (wide : Bool) (t : Shape α) (x : α) : implicitDomain wide t x ↔ valid wide t x := by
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
  | map key value hk hv =>
    exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun v =>
      forall_congr' fun _ => and_congr (hk k) (hv v)
  | set el ih =>
    exact and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => ih y
  | option el ih =>
    refine (CoreTypeDomain.option x _).trans ?_
    cases x with | none => rfl | some y => exact ih y
  | field project el rest hi hr => exact and_congr (hi (project x)) (hr x)
  | erased el ih => exact ih x
  | vector el ih =>
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact (CoreTypeDomain.sequence x.elems _).trans (forall_congr' fun z => forall_congr' fun _ => ih z)
  | payload active project el rest hi hr =>
    unfold implicitDomain valid
    rw [hi,hr]
    cases active x <;> simp

/-- BigInt takes every integer and BigUint every natural number, including
those above each machine word. -/
theorem big_integers (wide : Bool) (n : Int) :
    implicitDomain wide bigInt n ∧ (implicitDomain wide bigUint n ↔ ∃ k : Nat, n = (k : Int)) ∧
    ∀ w, (bounds w).2 < n → implicitDomain wide bigUint n ∧ ¬ implicitDomain wide (.machine w) n := by
  refine ⟨trivial, domain wide bigUint n, fun w h => ⟨?_, fun h' => Int.not_le.mpr h h'.2⟩⟩
  have pos : 0 ≤ (bounds w).2 := by cases w <;> decide +kernel
  exact Int.le_trans pos (Int.le_of_lt h)

/-- Slices of either type have the ordinary element limit. -/
theorem big_slices (xs : List Int) :
    (implicitDomain false (.slice bigInt) xs ↔ xs.length ≤ 65535) ∧
    (implicitDomain false (.slice bigUint) xs ↔ xs.length ≤ 65535 ∧ ∀ x ∈ xs, ∃ k : Nat, x = (k : Int)) :=
  ⟨(domain false (.slice bigInt) xs).trans (and_iff_left fun _ _ => trivial), domain false (.slice bigUint) xs⟩

end NativeProof.WellFormedDomain
