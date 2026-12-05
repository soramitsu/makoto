import audit.NativeProof.IntervalArithmetic

namespace NativeProof.IntervalArithmetic

def sub (a b : Interval) := add a (neg b)

def dispatch (op : Arithmetic) (a b : Interval) :=
  match transfer op with | .add => add a b | .sub => sub a b | .mul => product a b

def quotient (a b : Interval) : Interval :=
  match a.lo, b.lo with
  | some l, some d =>
    if divNumerator ≤ l ∧ divDenominator ≤ d then ⟨some 0, a.hi.map (fun h => h / d)⟩ else unknown
  | _, _ => unknown

theorem quotient_contains (a b : Interval) (x y : Int) (ha : Contains a x) (hb : Contains b y) :
    Contains (quotient a b) (x / y) := by
  unfold quotient
  split
  next l d al bl =>
    split
    next signs =>
      simp only [divNumerator, divDenominator] at signs
      have hx := ha.1 l al
      have hy := hb.1 d bl
      constructor
      · intro n hn
        have hz : 0 = n := Option.mem_some_iff.mp hn
        subst n
        exact Int.ediv_nonneg (by omega) (by omega)
      · intro high mem
        cases hi : a.hi with
        | none => simp [hi] at mem
        | some h =>
          simp [hi] at mem
          subst high
          exact (div_bounds _ _ _ _ (by omega) (ha.2 _ hi) (by omega) hy).2
    · exact unknown_contains _
  · exact unknown_contains _

def remainder (b : Interval) : Interval :=
  if b.lo.any (fun k => k > modLower) then ⟨some 0, b.hi.bind fun k => checked (k-1)⟩ else unknown

theorem remainder_contains (b : Interval) (x y : Int) (hb : Contains b y) :
    Contains (remainder b) (x % y) := by
  unfold remainder
  split
  next h =>
    have ypos : 0 < y := by
      cases lo : b.lo with
      | none => simp [lo] at h
      | some l =>
        simp [lo, modLower] at h
        have := hb.1 _ lo
        omega
    constructor
    · intro n hn
      have hz : 0 = n := Option.mem_some_iff.mp hn
      subst n
      exact Int.emod_nonneg _ (by omega)
    · intro u mem
      cases hi : b.hi with
      | none => simp [hi] at mem
      | some k =>
        simp only [hi, Option.bind_some] at mem
        rw [checked_value _ _ mem]
        exact (mod_bounds _ _ _ ypos (hb.2 _ hi)).2
  · exact unknown_contains _

inductive Scalar
  | literal (n : Int)
  | atom (id : Nat)
  | neg (a : Scalar)
  | add (a b : Scalar)
  | sub (a b : Scalar)
  | mul (a b : Scalar)
  | div (a b : Scalar)
  | mod (a b : Scalar)
  | choose (condition : Bool) (a b : Scalar)

def Scalar.value (v : Nat → Int) : Scalar → Int
  | .literal n => n
  | .atom i => v i
  | .neg a => -(a.value v)
  | .add a b => a.value v + b.value v
  | .sub a b => a.value v - b.value v
  | .mul a b => a.value v * b.value v
  | .div a b => a.value v / b.value v
  | .mod a b => a.value v % b.value v
  | .choose c a b => if c then a.value v else b.value v

/-- Each visited expression can intersect its own structural bound with an
already learned interval. Fuel exhaustion ignores all information at that node. -/
def infer (atoms : Nat → Interval) (learned : Scalar → Interval) : Nat → Scalar → Interval
  | 0, _ => unknown
  | fuel+1, e => Id.run do
    let recurse := infer atoms learned fuel
    let structural := match e with
      | .literal n => ((checked n).map exact).getD unknown
      | .atom i => atoms i
      | .neg a => neg (recurse a)
      | .add a b => dispatch .add (recurse a) (recurse b)
      | .sub a b => dispatch .sub (recurse a) (recurse b)
      | .mul a b => dispatch .mul (recurse a) (recurse b)
      | .div a b => quotient (recurse a) (recurse b)
      | .mod _ b => remainder (recurse b)
      | .choose _ a b => hull (recurse a) (recurse b)
    return intersection structural (learned e)

theorem infer_contains (atoms : Nat → Interval) (learned : Scalar → Interval) (v : Nat → Int)
    (hatoms : ∀ i, Contains (atoms i) (v i)) (hfacts : ∀ e, Contains (learned e) (e.value v))
    (fuel : Nat) (e : Scalar) : Contains (infer atoms learned fuel e) (e.value v) := by
  induction fuel generalizing e with
  | zero => exact unknown_contains _
  | succ fuel ih =>
    apply intersection_contains _ (hfacts e)
    cases e with
    | literal n =>
      change Contains (((checked n).map exact).getD unknown) n
      cases h : checked n with
      | none => exact unknown_contains _
      | some c =>
        exact (exact_iff _ _).mpr (checked_value _ _ h).symm
    | atom k => exact hatoms _
    | neg a => exact neg_contains _ _ (ih a)
    | add a b => exact add_contains (ih a) (ih b)
    | sub a b =>
      exact (by simpa only [Scalar.value, Int.sub_eq_add_neg] using add_contains (ih a) (neg_contains _ _ (ih b)))
    | mul a b => exact product_contains _ _ _ _ (ih a) (ih b)
    | div a b => exact quotient_contains _ _ _ _ (ih a) (ih b)
    | mod a b => exact remainder_contains _ _ _ (ih b)
    | choose c a b =>
      apply hull_contains
      cases c
      · exact Or.inr (ih b)
      · exact Or.inl (ih a)

theorem scalar_order (atoms : Nat → Interval) (learned : Scalar → Interval) (v : Nat → Int)
    (hatoms : ∀ i, Contains (atoms i) (v i)) (hfacts : ∀ e, Contains (learned e) (e.value v))
    (fuel : Nat) (op : Order) (a b : Scalar)
    (ok : acceptsOrder op (infer atoms learned fuel a) (infer atoms learned fuel b) = true) :
    orderHolds op (a.value v) (b.value v) :=
  order_sound _ _ _ _ _ (infer_contains _ _ _ hatoms hfacts _ a) (infer_contains _ _ _ hatoms hfacts _ b) ok

end NativeProof.IntervalArithmetic
