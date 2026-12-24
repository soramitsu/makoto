import ClosureAtomicCases

namespace NiuePay.ClosureAtomic
open NiuePay.ConcreteRam NiuePay.ClosureStorage
set_option autoImplicit false

variable {w : Nat}

/-- None means no store. Both conditional alternatives still return the old word. -/
def source (op : Op) (a cmp b : BitVec w) : Option (BitVec w) :=
  match sailOp op with
  | .plus => some (a + b)
  | .clear => some (a &&& ~~~b)
  | .xor => some (a ^^^ b)
  | .ior => some (a ||| b)
  | .sMax => some (if a.toInt ≤ b.toInt then b else a)
  | .sMin => some (if a.toInt ≤ b.toInt then a else b)
  | .uMax => some (if a.toNat ≤ b.toNat then b else a)
  | .uMin => some (if a.toNat ≤ b.toNat then a else b)
  | .swap => some b
  | .compare => if cmp = a then some b else none

/-- Primitive calls projected onto unsigned payloads and unbounded
    signed extrema followed by the low-width subrange operation. -/
def result (p : Prim) (a b : BitVec w) : BitVec w :=
  match p with
  | .plus => BitVec.ofNat w (a.toNat + b.toNat)
  | .clear => BitVec.ofNat w (a.toNat &&& (2^w - 1 - b.toNat))
  | .xor => BitVec.ofNat w (a.toNat ^^^ b.toNat)
  | .ior => BitVec.ofNat w (a.toNat ||| b.toNat)
  | .sMax => BitVec.ofInt w (max a.toInt b.toInt)
  | .sMin => BitVec.ofInt w (min a.toInt b.toInt)
  | .uMax => BitVec.ofNat w (max a.toNat b.toNat)
  | .uMin => BitVec.ofNat w (min a.toNat b.toNat)
  | .swap | .compare => b

def cmpfail (op : Op) (a cmp : BitVec w) :=
  cOp op == .compare && cmp.toNat != a.toNat

def generated (op : Op) (a cmp b : BitVec w) :=
  if !(cmpfail op a cmp) then some (result (cOp op) a b) else none

theorem operations (op : Op) (a cmp b : BitVec w) :
    generated op a cmp b = source op a cmp b := by
  unfold generated source cmpfail
  rw [binding]
  cases sailOp op with
  | clear =>
    simp [result,← BitVec.toNat_not,BitVec.ofNat_and]
  | plus | xor | ior | swap =>
    simp [result,BitVec.ofNat_add,BitVec.ofNat_xor,BitVec.ofNat_or]
  | sMax | sMin | uMax | uMin =>
    simp [result,Int.max_def,Int.min_def,Nat.max_def,Nat.min_def]
    split <;> simp
  | compare =>
    by_cases h : cmp = a
    · simp [result,h]
    · have h' : cmp.toNat ≠ a.toNat := mt BitVec.toNat_inj.mp h
      simp [h,h']

theorem suppressed (op : Op) (a cmp b : BitVec w) :
    generated op a cmp b = none ↔ (op = .CAS ∨ op = .GCSSS1) ∧ cmp ≠ a := by
  rw [operations]
  cases op <;> simp [source,sailOp]

variable {n : Nat}
abbrev Word (n : Nat) := BitVec (8*n)

def before (m : Memory) (a : Address) (n : Nat) : Word n :=
  BitVec.ofNat (8*n) (little m a n)

def trace (m : Memory) (a : Address) (n : Nat) (next : Option (Word n)) :=
  readTrace m a n ++ match next with
  | none => []
  | some v => writeTrace a n v.toNat

def update (m : Memory) (a : Address) (n : Nat) (next : Option (Word n)) :=
  match next with
  | none => m
  | some v => (writeLoop m a n v.toNat).1

theorem loadLoop (m : Memory) (a : Address) (n : Nat) :
    (readLoop m a n 0).1 = (before m a n).toNat := by
  have small := littleBound m a n
  simp only [readValue,Nat.mul_zero,Nat.zero_add,before,BitVec.toNat_ofNat]
  rw [Nat.pow_mul, Nat.mod_eq_of_lt small]

theorem effect (xs : Heap) (good : Unique xs) (a : Address) (next : Option (Word n)) :
    ∃ ys, run xs (trace (view xs) a n next) = some ys ∧
          view ys = update (view xs) a n next ∧ Unique ys := by
  have ok : replay (view xs) (trace (view xs) a n next) =
      some (update (view xs) a n next) := by
    unfold trace
    rw [appendReplay,← readOrder _ _ _ 0,readReplay]
    cases next with
    | none => rfl
    | some v =>
      change replay (view xs) (writeTrace a n v.toNat) = _
      rw [← writeOrder (view xs),writeReplay]
      rfl
  obtain ⟨ys,ran,h⟩ := (complete _ _ _).mpr ((exactReplay _ _ _).mp ok)
  exact ⟨ys,ran,h,preserves _ _ _ good ran⟩

theorem after (m : Memory) (a : Address) (size : n ≤ 2^64) (next : Option (Word n)) :
    before (update m a n next) a n = next.getD (before m a n) := by
  cases next with
  | none => rfl
  | some v =>
    apply BitVec.toNat_inj.mp
    rw [← loadLoop]
    have fit : v.toNat < 256^n := by
      have h := v.isLt
      rw [Nat.pow_mul] at h
      exact h
    exact exactRoundTrip m a n v.toNat size fit

theorem outside (m : Memory) (a p : Address) (next : Option (Word n))
    (other : ∀ i, i < n → p ≠ loc a i) :
    update m a n next p = m p := by
  cases next with
  | none => rfl
  | some v => exact unchanged m a p n v.toNat other

/-- The two sides share an endian conversion. Neither direction needs
    injectivity because the returned value and the memory are observed
    on opposite sides of that conversion. -/
def execute (m : Memory) (a : Address) (op : Op) (cmp b : Word n) (convert : Word n → Word n) :=
  let old := convert (BitVec.ofNat (8*n) (readLoop m a n 0).1)
  let next := (generated op old cmp b).map convert
  (old,trace m a n next)

theorem normal (xs : Heap) (good : Unique xs) (a : Address) (op : Op)
    (cmp b : Word n) (convert : Word n → Word n) (size : n ≤ 2^64) :
    let old := convert (before (view xs) a n)
    let next := (source op old cmp b).map convert
    let observed := execute (view xs) a op cmp b convert
    observed = (old,trace (view xs) a n next) ∧
    ∃ ys, run xs observed.2 = some ys ∧ Unique ys ∧
      before (view ys) a n = next.getD (before (view xs) a n) ∧
      ∀ p, (∀ i, i < n → p ≠ loc a i) → view ys p = view xs p := by
  intro old next observed
  have eq : observed = (old,trace (view xs) a n next) := by
    simp [observed,execute,loadLoop,operations,old,next]
  obtain ⟨ys,ran,h,inv⟩ := effect xs good a next
  refine ⟨eq,ys,by rw [eq]; exact ran,inv,?_,?_⟩
  · rw [h,after _ _ size]
  · intro p other
    rw [h,outside _ _ _ _ other]

#print axioms operations
#print axioms suppressed
#print axioms loadLoop
#print axioms effect
#print axioms after
#print axioms outside
#print axioms normal
end NiuePay.ClosureAtomic

