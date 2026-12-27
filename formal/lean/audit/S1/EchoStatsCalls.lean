import EchoStatsRules

/-! The forwarding closure checks the current pair before lending it.
    Its returned pair is a copy of the callee's published value. The
    consumer assertions use both of the callee's field equations. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoStats
open Schema Raw Full Goal WindowRows
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def copy (src dst : Term) : Rule :=
  ⟨[invariant src,dst.eq src],invariant dst⟩

def closure : List Rule :=
  [⟨[invariant (pair 0)],invariant (pair 0)⟩,copy (pair 3) (pair 4)]

theorem copyValid (src dst : Term) : Valid (copy src dst) := by
  intro p m ρ _ _ facts
  simp [copy,invariant,StatsRefinement.invariant] at facts ⊢
  rw [facts.2]
  exact facts.1

theorem closureValid : ∀ r ∈ closure, Valid r := by
  intro r mem
  simp only [closure,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · intro _ _ _ _ _ facts
    exact facts _ (.head [])
  · exact copyValid _ _

def equal (v : Term) (r s : Int) := PairQuestions.equal layout v r s

def forwarded (i : Nat) (r s x y : Int) : Rule :=
  let old := pair (i+2)
  let reply := pair (i+3)
  let now := pair (i+4)
  let next := min (r+x) top
  let initial := if i == 0 then
      [equal (pair 0) r s,(pair 1).eq (pair 0),old.eq (pair 1)]
    else [equal old r s]
  let left := (Term.field 1 0 reply).eq (PairQuestions.smaller (sum (.field 1 0 old) (.int x)) (.int top))
  let right := (Term.field 1 1 reply).eq (PairQuestions.smaller (sum (.field 1 1 old) (.int y))
    (.field 1 0 reply))
  ⟨initial ++ [left,right,now.eq reply],equal now next (min (s+y) next)⟩

theorem forwardedValid (i : Nat) (r s x y : Int) : Valid (forwarded i r s x y) := by
  intro p m ρ _ _ facts
  simp only [forwarded,List.forall_mem_append,List.forall_mem_cons] at facts ⊢
  obtain ⟨initial,one,two,now,_⟩ := facts
  have prior : (equal (pair (i+2)) r s).holds p ρ := by
    split at initial
    · simp [equal,PairQuestions.equal] at initial ⊢
      rw [initial.2.2,initial.2.1]
      exact initial.1
    · exact initial _ (.head [])
  simp only [equal,PairQuestions.equal,Term.and,Term.holdsAnd,Term.eq,Term.holdsEq,Term.valInt,
    layout] at prior now one two ⊢
  have a : (sum (.field 1 0 (pair (i+2))) (.int x)).val p ρ = .int (r+x) := by
    rw [sum,Term.valBin,prior.1,Term.valInt,Image.numInt,Image.numInt]; rfl
  have b : (sum (.field 1 1 (pair (i+2))) (.int y)).val p ρ = .int (s+y) := by
    rw [sum,Term.valBin,prior.2,Term.valInt,Image.numInt,Image.numInt]; rfl
  rw [PairQuestions.smallerValue a Term.valInt] at one
  rw [PairQuestions.smallerValue b one] at two
  simp only [Term.valField] at one two ⊢
  rw [now]
  exact ⟨one,two⟩

def consumer : List Rule :=
  [⟨[ordered (pair 2)],invariant (pair 2)⟩,forwarded 0 0 0 5 9,
   copy (pair 3) (pair 4),forwarded 2 5 5 7 2,
   copy (pair 5) (pair 6),forwarded 4 12 7 top top,
   copy (pair 7) (pair 8),forwarded 6 top top 1 1]

theorem consumerValid : ∀ r ∈ consumer, Valid r := by
  intro r mem
  simp only [consumer,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro p m ρ _ _ facts
    have ok : (ordered (pair 2)).holds p ρ := facts _ (.head [])
    simp [ordered,StatsRefinement.condition,bothHolds] at ok
    exact ok.2
  all_goals first | exact copyValid _ _ | exact forwardedValid _ _ _ _ _

#print axioms closureValid
#print axioms consumerValid
end Makoto.S1.HostLive.StaticFlow.EchoStats
