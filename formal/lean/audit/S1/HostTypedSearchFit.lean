import HostTypedSearchSamples
import HostTypedGuardedLaw

/-! Probe the origin and all unit vectors to propose an affine law.
    If any affine law is valid for the declaration, these samples
    uniquely determine its coefficients on the entire argument space.
    Replay, independently, must still establish such a law. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
open Schema
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def origin (n : Nat) := List.replicate n (0 : Int)

def units : Nat → List (List Int)
  | 0 => []
  | n+1 => (1::origin n) :: (units n).map (0::·)

def slopes (p : Schema.Program) (d i : Nat) (a : Int) :
    List (List Int) → Option (List Int)
  | [] => some []
  | x::xs => do return ((← point p d i x) - a) :: (← slopes p d i a xs)

def fit (p : Schema.Program) (d i k : Nat) : Option Form := do
  let a ← point p d i (origin k)
  return ⟨a,← slopes p d i a (units k)⟩

def coefficients : Nat → List Int → List Int
  | 0,_ => []
  | n+1,[] => 0 :: coefficients n []
  | n+1,x::xs => x :: coefficients n xs

variable {p : Schema.Program} {M : Meaning} {d i k : Nat} {xs : List Int} {v : Int}
    {t : Table} {g : SpecFn} {f h : Form}

theorem zeroes (k : Nat) (ws : List Int) : Form.dot ws (origin k) = 0 := by
  induction k generalizing ws with
  | zero => cases ws <;> rfl
  | succ k ih =>
    cases ws with
    | nil => rfl
    | cons a w => rw [origin,List.replicate_succ,Form.dot,Int.mul_zero,Int.zero_add]; exact ih _

theorem axes (k : Nat) (ws : List Int) :
    (units k).map (Form.dot ws) = coefficients k ws := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
    cases ws with
    | nil =>
      rw [units,List.map_cons,List.map_map,coefficients]
      exact congrArg (0 :: ·) (ih [])
    | cons a w =>
      have shift : Form.dot (a::w) ∘ (0::·) = Form.dot w := by
        funext x
        simp [Form.dot]
      rw [units,List.map_cons,List.map_map,shift,Form.dot,zeroes,ih,coefficients]
      simp

theorem predicted (eqs : Follows p M) (laws : ∀ c, Law p t M c)
    (idx : p.specFns[i]? = some g) (row : t[i]? = some h)
    (sample : point p d i xs = some v) : v = Form.run xs h := by
  obtain ⟨decl,matchFn,sig,pre,_⟩ := entered sample
  rw [idx] at matchFn
  obtain rfl := Option.some.inj matchFn
  have a := laws (i,xs.map Image.int) (ys := xs) rfl idx row sig (pre _)
  have b := (exactPoint eqs sample).symm.trans a
  simpa [Image.int,Image.num] using congrArg Image.num b

theorem recovered {vs : List (List Int)} {ws : List Int}
    (eqs : Follows p M) (laws : ∀ c, Law p t M c)
    (idx : p.specFns[i]? = some g) (row : t[i]? = some h)
    (pass : slopes p d i h.bias vs = some ws) :
    ws = vs.map (Form.dot h.weights) := by
  induction vs generalizing ws with
  | nil => cases pass; rfl
  | cons x xs ih =>
    simp only [slopes,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at pass
    obtain ⟨v,hit,tail,rest,rfl⟩ := pass
    rw [predicted eqs laws idx row hit,Form.run,ih rest,List.map_cons]
    simp
    omega

theorem unique (eqs : Follows p M) (laws : ∀ c, Law p t M c)
    (idx : p.specFns[i]? = some g) (row : t[i]? = some h)
    (ok : fit p d i k = some f) :
    f.bias = h.bias ∧ f.weights = coefficients k h.weights := by
  simp only [fit,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨a,hit,w,done,rfl⟩ := ok
  have eq := predicted eqs laws idx row hit
  rw [Form.run,zeroes,Int.add_zero] at eq
  subst a
  exact ⟨rfl,(recovered eqs laws idx row done).trans (axes _ _)⟩

#print axioms axes
#print axioms predicted
#print axioms recovered
#print axioms unique
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
