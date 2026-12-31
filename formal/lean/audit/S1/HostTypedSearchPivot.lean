import HostTypedWeightedReplay

/-! Search for a nonnegative combination by eliminating the first
    nonzero coefficient. Try newer facts first. An integral row may
    be divided by its leading coefficient before multiplication.
    Search bounds limit the number of pivots and each multiplier
    and divisor. Failure is inconclusive. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
open Schema
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

structure Piece where
  index : Nat
  divisor : Int
  scale : Int
  deriving DecidableEq

def leadingTerm (f : Form) := f.weights.zipIdx.find? (fun (a,_) => a != 0)

def step (limit : Nat) (q r : Form) (i : Nat) : Option Piece := do
  let (a,j) ← leadingTerm q
  let (b,k) ← leadingTerm r
  guard (j = k)
  let d : Int := if r.weights.all (fun x => decide (x % b.natAbs = 0)) then b.natAbs else 1
  let m := a / (b / d)
  guard (0 < d ∧ d ≤ limit ∧ 0 < m ∧ m ≤ limit ∧ (b / d) * m = a)
  guard (r.weights.all (fun x => decide (x % d = 0)))
  return ⟨i,d,m⟩

def residual (q r : Form) (e : Piece) := q.sub ((Weighted.divide r e.divisor).scale e.scale)

def decompose (rs : Rows) (limit : Nat) : Nat → Form → Option (List Piece)
  | 0,q => if tautology q then some [] else none
  | fuel+1,q =>
    if tautology q then some []
    else rs.zipIdx.reverse.findSome? fun (r,i) => do
      let e ← step limit q r i
      return e :: (← decompose rs limit fuel (residual q r e))

variable {q r : Form} {limit i fuel : Nat} {e : Piece} {rs : Rows} {xs : List Int}
    {parts : List Piece}

theorem dimension (ok : step limit q r i = some e) :
    e.index = i ∧ 0 < e.divisor ∧ e.divisor ≤ limit ∧ 0 < e.scale ∧ e.scale ≤ limit ∧
      r.weights.all (fun x => decide (x % e.divisor = 0)) = true := by
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨a,b,c,d,_⟩,_,div,rfl⟩ := ok
  exact ⟨rfl,a,b,c,d,div⟩

theorem restored (ok : step limit q r i = some e) (given : 0 ≤ Form.run xs r)
    (rest : 0 ≤ Form.run xs (residual q r e)) : 0 ≤ Form.run xs q := by
  obtain ⟨_,pos,_,use,_,div⟩ := dimension ok
  have nonneg := Int.mul_nonneg (Int.le_of_lt use) (Weighted.integral given pos div)
  rw [residual,Form.runSub,Form.runScale] at rest
  omega

theorem found (ok : decompose rs limit fuel q = some parts) :
    parts.length ≤ fuel ∧ ∀ xs, Holds xs rs → 0 ≤ Form.run xs q := by
  induction fuel generalizing q parts with
  | zero =>
    rw [decompose] at ok
    split at ok
    · cases ok
      exact ⟨Nat.le_refl _,fun xs _ => Guarded.constant (by assumption) xs⟩
    contradiction
  | succ n ih =>
    rw [decompose] at ok
    split at ok
    · cases ok
      exact ⟨Nat.zero_le _,fun xs _ => Guarded.constant (by assumption) xs⟩
    obtain ⟨⟨r,i⟩,inside,hit⟩ := List.exists_of_findSome?_eq_some ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨e,one,tail,next,rfl⟩ := hit
    obtain ⟨bound,rest⟩ := ih next
    have idx := List.mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp inside)
    exact ⟨Nat.succ_le_succ bound,fun xs facts =>
      restored one (facts r (List.mem_of_getElem? idx)) (rest xs facts)⟩

#print axioms dimension
#print axioms restored
#print axioms found
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Search
