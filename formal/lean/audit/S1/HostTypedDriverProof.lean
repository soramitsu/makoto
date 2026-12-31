import HostTypedDriverTerm

/-! A proof search on the regenerated term, checking positive
    lower bounds and strict decreases for open lexicographic ranks.
    Hypotheses are local to the branch that introduced them. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def elementary (hs : List Term) : Term → Bool
  | .prop q => q
  | .bin .eq a b => decide (a = b)
  | .bin .le (.int 0) b => decide (Term.bin .gt b (.int 0) ∈ hs)
  | .bin .lt (.bin .sub a (.int d)) b => decide (a = b ∧ 0 < d)
  | _ => false

def compare (p : Schema.Program) (n : Nat) (hs : List Term)
    (op : Op) (a b : Term) : Option Bool := do
  compareInt op (← value p hs n a) (← value p hs n b)

def prove (p : Schema.Program) : Nat → List Term → Term → Bool
  | 0,_,_ => false
  | n+1,hs,t =>
    decide (t ∈ hs) || elementary hs t ||
      match t with
      | .bin .and a b => prove p n hs a && prove p n hs b
      | .bin .or a b => prove p n hs a || prove p n hs b
      | .bin .imp a b => prove p n (a::hs) b
      | .bin op a b => decide (compare p n hs op a b = some true)
      | .not (.bin op a b) => decide (compare p n hs op a b = some false)
      | _ => false

variable [M : Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}
    {n : Nat} {a b t : Term} {op : Op} {bit : Bool}

theorem simple (facts : ∀ h ∈ hs, h.holds p ρ)
    (ok : elementary hs t = true) : t.holds p ρ := by
  unfold elementary at ok
  split at ok <;> try contradiction
  · exact ok
  · rw [Term.holdsEq,of_decide_eq_true ok]
  · have bound := facts _ (of_decide_eq_true ok)
    rw [Term.holdsGt] at bound
    exact Int.le_of_lt bound
  · obtain ⟨rfl,dec⟩ := of_decide_eq_true ok
    simp only [Term.holdsLt,Term.valBin,Term.valInt,Image.numInt,numeric]
    omega

theorem compared (eqs : Follows p M) (facts : ∀ h ∈ hs, h.holds p ρ)
    (ok : compare p n hs op a b = some bit) : (Term.bin op a b).holds p ρ ↔ bit = true := by
  simp only [compare,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,ex,y,ey,hit⟩ := ok
  exact comparedInt (valued eqs facts ex) (valued eqs facts ey) hit

theorem proved (eqs : Follows p M) (facts : ∀ h ∈ hs, h.holds p ρ)
    (ok : prove p n hs t = true) : t.holds p ρ := by
  induction n generalizing hs t with
  | zero => contradiction
  | succ n ih =>
    rw [prove.eq_def] at ok
    dsimp only at ok
    rcases Bool.or_eq_true_iff.mp ok with hit | more
    · rcases Bool.or_eq_true_iff.mp hit with known | easy
      · exact facts _ (of_decide_eq_true known)
      exact simple facts easy
    split at more <;> try contradiction
    · obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp more
      exact ⟨ih facts l,ih facts r⟩
    · rcases Bool.or_eq_true_iff.mp more with l | r
      · exact Or.inl (ih facts l)
      exact Or.inr (ih facts r)
    · rw [Term.holdsImp]
      intro premise
      apply ih _ more
      intro h mem
      rcases List.mem_cons.mp mem with rfl | found
      · exact premise
      exact facts h found
    · exact (compared eqs facts (of_decide_eq_true more)).mpr rfl
    · exact mt (compared eqs facts (of_decide_eq_true more)).mp Bool.false_ne_true

#print axioms simple
#print axioms compared
#print axioms proved
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
