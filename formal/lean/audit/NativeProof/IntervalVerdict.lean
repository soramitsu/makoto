import audit.NativeProof.IntervalFacts

namespace NativeProof.IntervalArithmetic

private def bothBounds (f : Int → Int → Bool) : Option Int → Option Int → Bool
  | some a, some b => f a b
  | _, _ => false

def compareRanges (a b : Interval) : FactOp → Bool
  | .le => acceptsOrder .le a b
  | .lt => acceptsOrder .lt a b
  | .ge => acceptsOrder .ge a b
  | .gt => acceptsOrder .gt a b
  | .equal => compareSingleton a.lo.isSome (decide (a.lo = a.hi)) (decide (a = b))
  | .unequal => bothBounds before a.hi b.lo || bothBounds after b.hi a.lo

theorem compare_sound (op : FactOp) (a b : Interval) (x y : Int)
    (hx : Contains a x) (hy : Contains b y) (yes : compareRanges a b op = true) :
    op.holds x y := by
  cases op with
  | le => exact order_sound .le _ _ _ _ hx hy yes
  | lt => exact order_sound .lt _ _ _ _ hx hy yes
  | ge => exact order_sound .ge _ _ _ _ hx hy yes
  | gt => exact order_sound .gt _ _ _ _ hx hy yes
  | equal =>
    rcases a with ⟨l,u⟩
    cases l <;> simp [compareRanges, compareSingleton] at yes
    rcases yes with ⟨ends,rfl⟩
    subst u
    simp [Contains, FactOp.holds] at *
    omega
  | unequal =>
    rcases a with ⟨l,u⟩
    rcases b with ⟨p,q⟩
    cases l <;> cases u <;> cases p <;> cases q <;>
      simp_all [compareRanges, bothBounds, before, after, Contains, FactOp.holds] <;> omega

def tag : FactOp → Relation
  | .le => .le | .lt => .lt | .ge => .ge | .gt => .gt | .equal => .eq | .unequal => .ne

private theorem same_int (r : FactOp) (x : Int) (proof : reflexive (tag r) = true) : r.holds x x := by
  cases r <;> simp_all [reflexive, tag, FactOp.holds]

inductive Proposition
  | atom (key : Nat)
  | truth
  | cmp (kind : FactOp) (a b : Nat)
  | conjunction (a b : Proposition)
  | disjunction (a b : Proposition)
  | implication (a b : Proposition)
  | equiv (a b : Proposition)
  deriving DecidableEq

def Proposition.holds (atoms : Nat → Prop) (v : Nat → Int) : Proposition → Prop
  | .atom k => atoms k
  | .truth => True
  | .cmp kind a b => kind.holds (v a) (v b)
  | .conjunction a b => a.holds atoms v ∧ b.holds atoms v
  | .disjunction a b => a.holds atoms v ∨ b.holds atoms v
  | .implication a b => a.holds atoms v → b.holds atoms v
  | .equiv a b => a.holds atoms v ↔ b.holds atoms v

/-- Resource exhaustion can stop a recursive subproof at any occurrence. The
fuel here gives a remaining depth. Any shared traversal budget may stop earlier. -/
def proveRange (known : Proposition → Bool) (store : Store) : Nat → Proposition → Bool
  | 0, _ => false
  | d+1, t => known t || match t with
    | .truth => true
    | .atom _ => false
    | .cmp r a b => if a = b then reflexive (tag r) else compareRanges (store a) (store b) r
    | .conjunction a b => bothProved (proveRange known store d a) (proveRange known store d b)
    | .disjunction a b => eitherProved (proveRange known store d a) (proveRange known store d b)
    | .implication a b => decide (a = b) && reflexive .imp
    | .equiv a b => decide (a = b) && reflexive .iff

theorem proves_sound (known : Proposition → Bool) (atoms : Nat → Prop) (v : Nat → Int)
    (store : Store) (good : Consistent v store) (facts : ∀ t, known t = true → t.holds atoms v)
    (d : Nat) (t : Proposition) (ok : proveRange known store d t = true) : t.holds atoms v := by
  induction d generalizing t with
  | zero => simp [proveRange] at ok
  | succ d ih =>
    simp only [proveRange, Bool.or_eq_true] at ok
    rcases ok with old | step
    · exact facts _ old
    cases t with
    | atom _ => contradiction
    | truth => trivial
    | cmp r a b =>
      by_cases eq : a = b
      · subst b
        exact same_int _ _ (by simpa using step)
      · exact compare_sound _ _ _ _ _ (good _) (good _) (by simpa [eq] using step)
    | conjunction a b =>
      simp only [bothProved, Bool.and_eq_true] at step
      obtain ⟨left,right⟩ := step
      exact ⟨ih a left, ih b right⟩
    | disjunction a b =>
      simp only [eitherProved, Bool.or_eq_true] at step
      rcases step with left | right
      · exact Or.inl (ih a left)
      · exact Or.inr (ih b right)
    | implication a b => simp [reflexive] at step; subst b; exact id
    | equiv a b => simp [reflexive] at step; subst b; exact Iff.rfl

abbrev Comparison := FactOp × Nat × Nat

def learnRound (facts : List Comparison) (s : Store) : Store :=
  facts.reverse.foldl (fun state f => observe state f.1 f.2.1 f.2.2) s

def attempt (known : Proposition → Bool) (facts : List Comparison) (d : Nat) (t : Proposition) :
    Nat → Store → Bool
  | 0, _ => exhausted
  | n+1, initial =>
    let next := learnRound facts initial
    proveRange known next d t || attempt known facts d t n next

theorem verdict (known : Proposition → Bool) (atoms : Nat → Prop) (v : Nat → Int)
    (facts : List Comparison) (d : Nat) (t : Proposition) (s : Store) (good : Consistent v s)
    (valid : ∀ f ∈ facts, f.1.holds (v f.2.1) (v f.2.2))
    (knownValid : ∀ p, known p = true → p.holds atoms v)
    (accepted : attempt known facts d t rounds s = true) : t.holds atoms v := by
  generalize rounds = n at accepted
  induction n generalizing s with
  | zero => simp [attempt, exhausted] at accepted
  | succ n ih =>
    have next : Consistent v (learnRound facts s) :=
      scan_sound _ _ good _ fun f hf => valid f (List.mem_reverse.mp hf)
    simp only [attempt, Bool.or_eq_true] at accepted
    rcases accepted with accepted | later
    · exact proves_sound _ _ _ _ next knownValid _ _ accepted
    · exact ih _ next later

end NativeProof.IntervalArithmetic
