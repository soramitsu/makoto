import ScalarWords

/-! Only the 3-, 4- and 5-bit immediate classes need opcode conditions.
The zero rejection and size rejection are before the corresponding calls. -/
namespace NiuePay.Scalar
open ExecutionOperands
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def findSet {w : Nat} (reverse : Bool) (x : BitVec w) : Option Nat :=
  let positions := List.range w
  (if reverse then positions.reverse else positions).find? x.getLsbD

/-- Visit the emitted counter, including the failure test at each entry.
The fuel includes the first iteration outside the interval. -/
def scan (up : Bool) (n value : Nat) (i : Int) : Nat → Option Int
  | 0 => none
  | fuel+1 =>
    if i < 0 ∨ (n : Int) ≤ i then some (if up then n else -1)
    else if ((value >>> i.toNat) &&& 1) == 1 then some i
    else scan up n value (if up then i+1 else i-1) fuel

theorem high_all : ∀ x : BitVec 4,
    scan false 4 x.toNat 3 5 = some (((findSet true x).map Int.ofNat).getD (-1)) ∧
    (x.toNat ≠ 0 → ∃ i ≤ 3, findSet true x = some i) := by
  have tab : ∀ x : BitVec 4,
      scan false 4 x.toNat 3 5 = some (((findSet true x).map Int.ofNat).getD (-1)) ∧
      (x.toNat ≠ 0 → (findSet true x).any (· ≤ 3) = true) := by decide
  intro x
  refine ⟨(tab x).1,fun nz => ?_⟩
  have h := (tab x).2 nz
  cases e : findSet true x with
  | none => simp [e] at h
  | some i => exact ⟨i,by simpa [e] using h,rfl⟩

theorem low_all : ∀ x : BitVec 5,
    scan true 5 x.toNat 0 6 = some (((findSet false x).getD 5 : Nat) : Int) ∧
    ((findSet false x).getD 5 ≤ 3 ↔ x.toNat % 16 ≠ 0) := by decide

inductive Gate where
  | any | immh | imm5 | imm3H

def admissible (e : Inputs) : Gate → Prop
  | .any => True
  | .immh => (field e 19 4 (by decide)).src.toNat ≠ 0
  | .imm5 => (field e 16 5 (by decide)).src.toNat % 16 ≠ 0
  | .imm3H => (field e 19 3 (by decide)).src.toNat ≠ 0

def highest (e : Inputs) (h : admissible e .immh) : N 0 3 :=
  let x := field e 19 4 (by decide)
  let z := lift x (fun a => (findSet true a).getD 0)
    (fun a => Int.toNat <$> scan false 4 a.toNat 3 5) (by
      obtain ⟨i,_,eq⟩ := (high_all x.src).2 h
      simp [(high_all x.src).1,eq])
  ⟨z,Nat.zero_le _,by
    obtain ⟨i,le,eq⟩ := (high_all x.src).2 h
    change (findSet true x.src).getD 0 ≤ 3
    simpa [eq] using le⟩

def lowest (e : Inputs) (h : admissible e .imm5) : N 0 3 :=
  let x := field e 16 5 (by decide)
  let z := lift x (fun a => (findSet false a).getD 5)
    (fun a => Int.toNat <$> scan true 5 a.toNat 0 6) (by simp [(low_all x.src).1])
  ⟨z,Nat.zero_le _,(low_all x.src).2.mpr h⟩

def positive3 (e : Inputs) (h : admissible e .imm3H) : N 1 7 :=
  let x := unsigned (field e 19 3 (by decide)) (by decide)
  ⟨x.toTwin,Nat.pos_of_ne_zero h,x.upper⟩

structure Shape where
  guard : Gate
  run : (e : Inputs) → admissible e guard → Output

theorem exact_value (shape : Shape) (e : Inputs) (ok : admissible e shape.guard) :
    (shape.run e ok).dst = some (shape.run e ok).src :=
  (shape.run e ok).agreement

#print axioms high_all
#print axioms low_all
#print axioms highest
#print axioms lowest
#print axioms positive3
#print axioms exact_value
end NiuePay.Scalar
