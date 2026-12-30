import HostTypedSymbolicForms

/-! Check symbolic arguments and guards over an unbounded integer
    ray in the first coordinate and arbitrary integers elsewhere. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def Domain : List Int → Prop
  | [] => False
  | x::_ => 0 ≤ x

namespace Form

def lower (f : Form) (n : Int) : Bool :=
  decide (n ≤ f.bias) &&
    match f.weights with
    | [] => true
    | a::tail => decide (0 ≤ a) && tail.all (· == 0)

def allowed : List Form → Bool
  | [] => false
  | f::_ => lower f 0

def arithmetic (op : SpecBinOp) (a b : Form) : Option Form :=
  match op with
  | .Add => some (add a b)
  | .Sub => some (sub a b)
  | .Mul =>
    if a.weights.all (· == 0) then some (scale a.bias b)
    else if b.weights.all (· == 0) then some (scale b.bias a)
    else none
  | _ => none

def greater (a b : Form) : Option Bool :=
  if lower (sub a b) 1 then some true else if lower (sub b a) 0 then some false else none

def test (op : SpecBinOp) (a b : Form) : Option Bool :=
  match op with
  | .Gt => greater a b
  | .Lt => greater b a
  | .Le => (!·) <$> greater a b
  | .Ge => (!·) <$> greater b a
  | _ => none

variable {xs : List Int} {args : List Form} {f a b : Form} {n : Int} {bit : Bool} {op : SpecBinOp}

theorem bound (d : Domain xs) (ok : lower f n = true) : n ≤ run xs f := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    change 0 ≤ x at d
    rw [run]
    obtain ⟨bias,terms⟩ := Bool.and_eq_true_iff.mp ok
    have low := of_decide_eq_true bias
    split at terms
    · rename_i h
      simpa [h,dot] using low
    rename_i a tail h
    obtain ⟨pos,z⟩ := Bool.and_eq_true_iff.mp terms
    rw [h,dot,zeroDot z]
    have := Int.mul_nonneg (of_decide_eq_true pos) d
    omega

theorem domain (d : Domain xs) (ok : allowed args = true) : Domain (args.map (run xs)) := by
  cases args with
  | nil => contradiction
  | cons a rest => exact bound d ok

theorem calculated (ok : arithmetic op a b = some f) (xs : List Int) (q : Bool) :
    meanBinary op q (.int (run xs a)) (.int (run xs b)) = .int (run xs f) := by
  unfold arithmetic at ok
  split at ok <;> try contradiction
  · cases ok; rw [runAdd]; rfl
  · cases ok; rw [runSub]; rfl
  split at ok
  · rename_i zero
    cases ok
    have eq : run xs a = a.bias := by rw [run,zeroDot zero,Int.add_zero]
    rw [runScale,eq]; rfl
  split at ok <;> try contradiction
  rename_i zero
  cases ok
  have eq : run xs b = b.bias := by rw [run,zeroDot zero,Int.add_zero]
  rw [runScale,eq,Int.mul_comm b.bias]; rfl

theorem compared (d : Domain xs) (ok : greater a b = some bit) :
    run xs a > run xs b ↔ bit = true := by
  unfold greater at ok
  split at ok
  · rename_i lt
    cases ok
    have := bound d lt
    rw [runSub] at this
    exact ⟨fun _ => rfl,fun _ => by omega⟩
  split at ok <;> try contradiction
  rename_i le
  cases ok
  have := bound d le
  rw [runSub] at this
  simp [show run xs a ≤ run xs b by omega]

theorem tested (d : Domain xs) (ok : test op a b = some bit) (q : Bool) :
    (meanBinary op q (.int (run xs a)) (.int (run xs b))).yes ↔ bit = true := by
  unfold test at ok
  split at ok <;> try contradiction
  · simp only [meanBinary,judgedYes,Goal.compared,intOp,Image.numInt]
    exact compared d ok
  · simp only [meanBinary,judgedYes,Goal.compared,intOp,Image.numInt]
    exact compared d ok
  all_goals
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    have eq := compared d hit
    simp only [meanBinary,judgedYes,Goal.compared,intOp,Image.numInt,Bool.not_eq_true']
    cases v <;> simp at eq ⊢ <;> omega

#print axioms bound
#print axioms domain
#print axioms calculated
#print axioms tested
end Form
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
