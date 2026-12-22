import ExecutionOperands

/-! Typed denotations of decoder expressions. Each constructor supplies
two evaluators, with a proof that every emitted conversion succeeds.
Machine addresses, the GMP representation and allocation are external. -/
namespace NiuePay.Scalar
open ExecutionOperands
set_option autoImplicit false

structure Twin (α : Type) where
  src : α
  dst : Option α
  agreement : dst = some src

structure N (low high : Nat) extends Twin Nat where
  lower : low ≤ src
  upper : src ≤ high

abbrev W (n : Nat) := Twin (BitVec n)
abbrev Arg := Argument Unit
abbrev Output := Twin Arg

structure Inputs where
  word : Nat
  active : String → (n : Nat) → Fin (n+1)
  t32 : Bool
  it : BitVec 8
  simd : BitVec 1 → BitVec 4 → BitVec 8 → BitVec 64

variable {α β γ : Type} {l h m k w v : Nat}

def literal (x : α) : Twin α := ⟨x,some x,rfl⟩
def lift (x : Twin α) (f : α → β) (g : α → Option β)
    (ok : g x.src = some (f x.src)) : Twin β :=
  ⟨f x.src,x.dst.bind g,by rw [x.agreement]; exact ok⟩

def binary (x : Twin α) (y : Twin β) (f : α → β → γ) (g : α → β → Option γ)
    (ok : g x.src y.src = some (f x.src y.src)) : Twin γ :=
  ⟨f x.src y.src, (do let a ← x.dst; let b ← y.dst; g a b),
    by rw [x.agreement,y.agreement]; exact ok⟩

def num (i : Nat) : N i i := ⟨literal i,Nat.le_refl _,Nat.le_refl _⟩

def bounded (x : N l h) (ok : h < 2^63) : Twin Int :=
  lift x.toTwin (fun n => n) (fun n => getSigned n)
    (if_pos (by have := x.upper; unfold fits; omega))

def number (x : N l h) (ok : h < 2^63) : Output :=
  lift (bounded x ok) .number (some ∘ .number) rfl

def difference (x : N l h) (y : N m k) (ok : h < 2^63 ∧ k < 2^63) : Output :=
  binary (bounded x ok.1) (bounded y ok.2) (fun a b => .number (a-b))
    (fun a b => .number <$> getSigned (a-b)) (by
      have xl := x.upper
      have yl := y.upper
      change Argument.number <$> getSigned ((x.src : Int) - y.src) = _
      rw [getSigned,if_pos (by unfold fits; omega)]
      rfl)

def opposite (x : N l h) (ok : h < 2^63) : Output :=
  lift (bounded x ok) (fun a => .number (-a))
    (fun a => .number <$> getSigned ((-1)*a)) (by
      have xu := x.upper
      change Argument.number <$> getSigned ((-1)*(x.src : Int)) = _
      rw [Int.neg_one_mul,getSigned,if_pos (by unfold fits; omega)]
      rfl)

def plus (x : N l h) (y : N m k) (ok : h+k < 2^63) : N (l+m) (h+k) :=
  let z := binary x.toTwin y.toTwin (· + ·)
    (fun a b => if a+b < 2^63 then some (a+b) else none)
    (if_pos (Nat.lt_of_le_of_lt (Nat.add_le_add x.upper y.upper) ok))
  ⟨z,Nat.add_le_add x.lower y.lower,Nat.add_le_add x.upper y.upper⟩

def product (x : N l h) (y : N m k) (ok : h*k < 2^63) : N (l*m) (h*k) :=
  let z := binary x.toTwin y.toTwin (· * ·)
    (fun a b => if a*b < 2^63 then some (a*b) else none)
    (if_pos (Nat.lt_of_le_of_lt (Nat.mul_le_mul x.upper y.upper) ok))
  ⟨z,Nat.mul_le_mul x.lower y.lower,Nat.mul_le_mul x.upper y.upper⟩

def scale (x : N l h) (y : N m k) (ok : k < 64 ∧ h*2^k < 2^63) :
    N (l*2^m) (h*2^k) :=
  let hi := Nat.mul_le_mul x.upper (Nat.pow_le_pow_right (n:=2) (by decide) y.upper)
  let z := binary x.toTwin y.toTwin (fun a b => a*2^b)
    (fun a b => if b < 64 ∧ a <<< b < 2^63 then some (a <<< b) else none)
    (by dsimp only; rw [Nat.shiftLeft_eq,if_pos ⟨Nat.lt_of_le_of_lt y.upper ok.1,Nat.lt_of_le_of_lt hi ok.2⟩])
  ⟨z,Nat.mul_le_mul x.lower (Nat.pow_le_pow_right (n:=2) (by decide) y.lower),hi⟩

def quotient (x : N l h) (y : N m k) (pos : 0 < m) : N 0 (h / m) :=
  let z := binary x.toTwin y.toTwin (· / ·)
    (fun a b => if b = 0 then none else some ((a : Int).tdiv b).toNat)
    (by dsimp only; rw [if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos y.lower)),
             Int.tdiv_eq_ediv_of_nonneg (by omega), ← Int.natCast_ediv,Int.toNat_natCast])
  ⟨z,Nat.zero_le _,Nat.le_trans (Nat.div_le_div_right x.upper) (Nat.div_le_div_left y.lower pos)⟩

def remainder (x : N l h) (y : N m k) (pos : 0 < m) : N 0 (k-1) :=
  let z := binary x.toTwin y.toTwin (· % ·)
    (fun a b => if b = 0 then none else some (((a : Int) % (b : Int)).toNat))
    (by dsimp only; rw [if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos y.lower)),← Int.natCast_emod,
             Int.toNat_natCast])
  ⟨z,Nat.zero_le _,Nat.le_sub_one_of_lt
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.lt_of_lt_of_le pos y.lower)) y.upper)⟩

def compareNat (eq : Bool) (x : N l h) (y : N m k) : Twin Bool :=
  binary x.toTwin y.toTwin (fun a b => decide (a = b) == eq)
    (fun a b => some (if eq then a == b else !(a == b))) (by cases eq <;> simp <;> exact Bool.eq_iff_iff.mpr (by simp))

def disj (x y : Twin Bool) : Twin Bool :=
  ⟨x.src || y.src,(do let a ← x.dst; if a then some true else y.dst),by
    rw [x.agreement,y.agreement]; cases x.src <;> rfl⟩

def conj (x y : Twin Bool) : Twin Bool :=
  ⟨x.src && y.src,(do let a ← x.dst; if a then y.dst else some false),by
    rw [x.agreement,y.agreement]; cases x.src <;> rfl⟩

def negate (x : Twin Bool) := lift x (!·) (fun a => some (!a)) rfl
def flag (x : Twin Bool) : Output := lift x .boolVal (some ∘ .boolVal) rfl

def choose (b : Bool) (x y : Twin α) : Twin α :=
  ⟨if b then x.src else y.src,if b then x.dst else y.dst,by
    rw [x.agreement,y.agreement]; cases b <;> rfl⟩

def select (b : Bool) (x : N l h) (y : N m k) : N (min l m) (max h k) :=
  ⟨choose b x.toTwin y.toTwin,by
    have := x.lower
    have := y.lower
    cases b <;> simp [choose] <;> omega,by
    have := x.upper
    have := y.upper
    cases b <;> simp [choose] <;> omega⟩

#print axioms difference
#print axioms opposite
#print axioms plus
#print axioms product
#print axioms scale
#print axioms quotient
#print axioms remainder
#print axioms compareNat
#print axioms disj
#print axioms conj
#print axioms select
end NiuePay.Scalar
