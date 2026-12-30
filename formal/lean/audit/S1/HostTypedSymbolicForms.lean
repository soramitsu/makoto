import HostTypedDriverOps

/-! Affine forms of arbitrary dimension. A missing coefficient
    contributes zero. Proofs below do not bound any integer value. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


structure Form where
  bias : Int
  weights : List Int
  deriving DecidableEq

namespace Form

def dot : List Int → List Int → Int
  | a::as,x::xs => a*x + dot as xs
  | _,_ => 0

def sum : List Int → List Int → List Int
  | [],bs => bs
  | as,[] => as
  | a::as,b::bs => (a+b) :: sum as bs

def run (xs : List Int) (f : Form) := f.bias + dot f.weights xs
def constant (n : Int) : Form := ⟨n,[]⟩
def add (f g : Form) : Form := ⟨f.bias+g.bias,sum f.weights g.weights⟩
def scale (k : Int) (f : Form) : Form := ⟨k*f.bias,f.weights.map (k*·)⟩
def sub (f g : Form) : Form := add f (scale (-1) g)
def zero (f : Form) := decide (f.bias = 0) && f.weights.all (· == 0)
def equal (f g : Form) := zero (sub f g)

theorem sumDot (as bs xs : List Int) : dot (sum as bs) xs = dot as xs + dot bs xs := by
  induction as generalizing bs xs with
  | nil => cases xs <;> simp [sum,dot]
  | cons a as ih =>
    cases bs with
    | nil => cases xs <;> simp [sum,dot]
    | cons b bs =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [sum,dot,Int.add_mul,ih]
        omega

theorem scaleDot (k : Int) (as xs : List Int) :
    dot (as.map (k*·)) xs = k * dot as xs := by
  induction as generalizing xs with
  | nil => cases xs <;> simp [dot]
  | cons a as ih =>
    cases xs with
    | nil => simp [dot]
    | cons x xs => simp only [List.map_cons,dot,ih,Int.mul_add,Int.mul_assoc]

variable {f g : Form}

@[simp] theorem runConst (xs : List Int) (n : Int) : run xs (constant n) = n := by
  cases xs <;> simp [run,constant,dot]

@[simp] theorem runAdd (xs : List Int) (a b : Form) : run xs (add a b) = run xs a + run xs b := by
  simp only [run,add,sumDot]
  omega

@[simp] theorem runScale (xs : List Int) (k : Int) (a : Form) :
    run xs (scale k a) = k * run xs a := by simp [run,scale,scaleDot,Int.mul_add]

@[simp] theorem runSub (xs : List Int) (a b : Form) : run xs (sub a b) = run xs a - run xs b := by
  simp only [sub,runAdd,runScale]
  omega

theorem zeroDot {as : List Int} (ok : as.all (· == 0) = true) (xs : List Int) : dot as xs = 0 := by
  induction as generalizing xs with
  | nil => cases xs <;> rfl
  | cons a as ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,hit⟩ := ok
    cases xs <;> simp [dot,ih hit]

theorem same (ok : equal f g = true) (xs : List Int) : run xs f = run xs g := by
  obtain ⟨b,z⟩ := Bool.and_eq_true_iff.mp ok
  have h : run xs (sub f g) = 0 := by rw [run,of_decide_eq_true b,zeroDot z,Int.add_zero]
  rw [runSub] at h
  omega

def combination : List Int → List Form → Form
  | a::as,x::xs => add (scale a x) (combination as xs)
  | _,_ => constant 0

def apply (f : Form) (args : List Form) := add (constant f.bias) (combination f.weights args)

theorem runCombination (xs as : List Int) (args : List Form) :
    run xs (combination as args) = dot as (args.map (run xs)) := by
  induction as generalizing args with
  | nil => cases args <;> simp [combination,dot]
  | cons a as ih =>
    cases args <;> simp [combination,dot,ih]

theorem substitution (xs : List Int) (f : Form) (args : List Form) :
    run xs (apply f args) = run (args.map (run xs)) f := by
  rw [apply,runAdd,runConst,runCombination]
  rfl

#print axioms runSub
#print axioms same
#print axioms substitution
end Form
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
