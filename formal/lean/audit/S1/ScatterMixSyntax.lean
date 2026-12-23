import ScatterMixLayout

/-! One independently constrained runtime index per slice. Enumerate
exactly the equal-root pairs in formal order, including the donor. -/
namespace Makoto.S1.ScatterMix
open Forest (size allocPlan callSites binding)

structure Arg where
  root : Nat
  lo : Nat
  cap : Nat
  stop : Nat
  deriving Inhabited

structure Shape where
  sizes : List Nat
  args : List Arg

abbrev Shape.m (q : Shape) := q.sizes.length
abbrev Shape.n (q : Shape) := q.args.length
def Shape.arg (q : Shape) (j : Nat) := q.args[j]?.getD default
def Shape.root (q : Shape) (j : Nat) := (q.arg j).root
def Shape.lo (q : Shape) (j : Nat) := (q.arg j).lo
def Shape.cap (q : Shape) (j : Nat) := (q.arg j).cap
def Shape.stop (q : Shape) (j : Nat) := (q.arg j).stop
def Shape.idx (q : Shape) (j : Nat) := q.m+j
-- The common allocation adapter takes the slot immediately before x.
def Shape.u (q : Shape) := q.m+q.n-1
def Shape.dst (q : Shape) := q.u+2

def Shape.Bounded (q : Shape) :=
  3 ≤ q.n ∧ (∀ s ∈ q.sizes, s ≤ 65535) ∧
    ∀ j ∈ List.range q.n, q.root j < q.m ∧ q.lo j ≤ q.cap j ∧
      q.cap j < 2^64 ∧ q.stop j < 2^64

def pairSites (js : List Loans.Loan) :=
  js.flatMap fun i =>
    (js.filter fun j => i.formal < j.formal && i.place.root == j.place.root).map fun j =>
      (i.formal,j.formal)

def Shape.pairs (q : Shape) := pairSites (plan q.n q.root q.dst).loans

def Shape.Safe (q : Shape) :=
  (∀ j ∈ List.range q.n, q.cap j < q.stop j ∧ q.stop j ≤ size q.sizes (q.root j)) ∧
    ∀ p ∈ q.pairs, q.stop p.1 ≤ q.lo p.2 ∨ q.stop p.2 ≤ q.lo p.1

instance (q : Shape) : Decidable q.Bounded := by unfold Shape.Bounded; infer_instance
instance (q : Shape) : Decidable q.Safe := by unfold Shape.Safe; infer_instance

def Shape.Input (q : Shape) (k : Nat → Nat) :=
  ∀ j < q.n, q.lo j ≤ k j ∧ k j ≤ q.cap j

def plans (q : Shape) : List (Nat × Mixed.Plan) :=
  [(0,allocPlan q.u q.dst),(q.n+2,plan q.n q.root q.dst)]

def Connected (p : Schema.Program) (q : Shape) :=
  (callSites p).map (fun s => (s.site,binding p s)) =
    (plans q).map (fun c => (c.1,some c.2))

variable {q : Shape} {i j : Nat} {k : Nat → Nat}

theorem pair_iff : (i,j) ∈ q.pairs ↔ i < q.n ∧ j < q.n ∧ i < j ∧ q.root i = q.root j := by
  simp [Shape.pairs,pairSites,plan,List.mem_flatMap,List.mem_filter,loan]
  grind

theorem Shape.bound (b : q.Bounded) (lt : j < q.n) : q.root j < q.m :=
  (b.2.2 j (List.mem_range.mpr lt)).1

theorem Shape.layout (b : q.Bounded) (ok : q.Safe) (input : q.Input k) :
    Layout q.n q.root q.dst k q.stop q.sizes := by
  refine ⟨b.1,by unfold dst u m; omega,fun _ => bound b,?_,?_⟩
  · intro j lt
    obtain ⟨inside,room⟩ := ok.1 j (List.mem_range.mpr lt)
    exact ⟨Nat.lt_of_le_of_lt (input _ lt).2 inside,room⟩
  intro i li j lj ne same
  have sep : q.stop i ≤ q.lo j ∨ q.stop j ≤ q.lo i := by
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · exact ok.2 (i,j) (pair_iff.mpr ⟨li,lj,h,same⟩)
    exact (ok.2 (j,i) (pair_iff.mpr ⟨lj,li,h,same.symm⟩)).symm
  exact sep.imp (fun l => Nat.le_trans l (input _ lj).1) (fun l => Nat.le_trans l (input _ li).1)

end Makoto.S1.ScatterMix
