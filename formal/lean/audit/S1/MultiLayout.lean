import MultiFacts

/-! A single finite valuation assigns a value to every generated variable,
including variables in skipped arms. This lets later rows use every fact
of all the earlier calls without assuming the existence of a model. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

structure Cell where
  number : Int := 0
  flag : Bool := false
  bytes : List Int := []
  deriving Inhabited

def scalar (k : Nat) : Cell := {number := ↑k}
def bit (b : Bool) : Cell := {flag := b}
def zeros (n : Nat) := List.replicate n (0 : Int)
def arrays (n m : Nat) : List Cell := [{bytes := zeros n},{bytes := zeros m}]

def Cell.read (ρ : Env) (i : Nat) (c : Cell) :=
  ρ.ints i = c.number ∧ ρ.flags i = c.flag ∧ ρ.lists i = c.bytes

def Fills (ρ : Env) (i : Nat) (xs : List Cell) :=
  ∀ (j : Nat) (a : Cell), xs[j]? = some a → a.read ρ (i+j)

def envOf (xs : List Cell) : Env where
  ints i := (xs[i]?.getD default).number
  flags i := (xs[i]?.getD default).flag
  lists i := (xs[i]?.getD default).bytes

theorem full (xs : List Cell) : Fills (envOf xs) 0 xs := by
  intro j a h
  simp [Cell.read,envOf,h]

variable {ρ : Env} {i k n m : Nat} {c : Cell} {xs ys : List Cell}

theorem fills_cons : Fills ρ i (c::xs) ↔ c.read ρ i ∧ Fills ρ (i+1) xs := by
  constructor
  · intro h
    refine ⟨h 0 c rfl,?_⟩
    intro j a hj
    rw [show i+1+j = i+(j+1) by omega]
    exact h (j+1) a hj
  · rintro ⟨h,t⟩ (_|j) a hj
    · cases Option.some.inj hj
      exact h
    · rw [show i+(j+1) = i+1+j by omega]
      exact t j a hj

theorem fills_append : Fills ρ i (xs ++ ys) ↔ Fills ρ i xs ∧ Fills ρ (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [Fills]
  | cons a rest ih =>
    rw [List.cons_append,fills_cons,ih,fills_cons,List.length_cons,and_assoc]
    rw [show i+1+rest.length = i+(rest.length+1) by omega]

def Zero (ρ : Env) (n m r : Nat) :=
  ρ.lists r = zeros n ∧ ρ.lists (r+1) = zeros m

theorem Fills.zero (h : Fills ρ i (arrays n m)) : Zero ρ n m i := by
  obtain ⟨p,q⟩ := fills_cons.mp h
  exact ⟨p.2.2,(fills_cons.mp q).1.2.2⟩

theorem Zero.lengths (h : Zero ρ n m i) : Lengths ρ n m i := by
  simp [Lengths,h.1,h.2,zeros]

theorem zeros_set (j : Int) : V2.list_set (zeros n) j 0 = zeros n := by
  unfold V2.list_set Makoto.Seq.update
  split
  · generalize j.toNat = u
    unfold zeros
    induction n generalizing u with
    | zero => simp
    | succ n ih => cases u <;> simp [List.replicate_succ,ih]
  · rfl

def samples (n m k : Nat) (fixed : Option Nat) :=
  [scalar (fixed.getD k),scalar k,scalar 0,scalar 0] ++ arrays n m

def Code.probe (n m k : Nat) : Code → List Cell
  | .done => []
  | .call _ fixed more => samples n m k fixed ++ more.probe n m k
  | .guard cap yes more =>
    ([bit (decide (k < cap))] ++ yes.probe n m k ++ arrays n m) ++ more.probe n m k

theorem Code.layout (code : Code) (s : Cursor) (n m k i : Nat) :
    (code.gen i s).next.base = s.base + (code.probe n m k).length := by
  induction code generalizing s with
  | done => rfl
  | call rev fixed more ih =>
    rw [gen,probe]
    simp only [Piece.seq,ih,List.length_append]
    change s.base+6+_ = s.base+(6+_)
    omega
  | guard cap yes more inside ih =>
    rw [gen,probe]
    simp only [Piece.seq,ih,Cursor.choose,inside,Cursor.enter,List.length_append,arrays,
      List.length_cons,List.length_nil]
    omega

end Makoto.S1.Multi
