import DataStreamOffsets

/-! Recover a numeric comparison only when the branch's Boolean
    is known on this path. False branches reverse a comparison,
    with the correct one-unit change for strict integer bounds.
    Implications left by joins do not become unconditional facts. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def atom : Bool → Term → List Edge
  | true,.bin .le a b | true,.bin .ge b a => [edge a b 0]
  | true,.bin .lt a b | true,.bin .gt b a => [edge a b (-1)]
  | false,.bin .le a b | false,.bin .ge b a => [edge b a (-1)]
  | false,.bin .lt a b | false,.bin .gt b a => [edge b a 0]
  | true,.bin .eq a b => [edge a b 0,edge b a 0]
  | _,_ => []

def learn (hs : List Term) : Term → List Edge
  | .bin .eq a (.test _ t) =>
    if hs.any (support a true) then atom true t
    else if hs.any (support a false) then atom false t
    else []
  | .not t => atom false t
  | t => atom true t

def network (hs : List Term) := hs.flatMap (learn hs)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}
    {a t : Term} {flag b : Bool}

theorem atoms (fact : t.holds p ρ ↔ b = true) : ∀ e ∈ atom b t, e.Truth p ρ := by
  unfold atom
  split <;> simp [le,lt] at fact ⊢ <;> first | omega | rw [fact];simp

theorem tested (ok : hs.any (support a b) = true)
    (eq : (a.eq (.test flag t)).holds p ρ)
    (facts : ∀ h ∈ hs, h.holds p ρ) : t.holds p ρ ↔ b = true := by
  have known := inferred ok facts
  change a.val p ρ = Goal.judged (t.holds p ρ) at eq
  rw [eq] at known
  rw [← judgedYes (P := t.holds p ρ),known]
  cases b <;> simp [Image.yes,Image.bool]

theorem learned (fact : t.holds p ρ) (facts : ∀ h ∈ hs, h.holds p ρ) :
    ∀ e ∈ learn hs t, e.Truth p ρ := by
  unfold learn
  split
  · split
    · exact atoms (tested (by assumption) fact facts)
    split
    · exact atoms (tested (by assumption) fact facts)
    simp
  · rw [Term.holdsNot] at fact
    exact atoms (by simp [fact])
  exact atoms (by simp [fact])

theorem justified (facts : ∀ h ∈ hs, h.holds p ρ) :
    ∀ e ∈ network hs, e.Truth p ρ := by
  intro e mem
  obtain ⟨t,here,hit⟩ := List.mem_flatMap.mp mem
  exact learned (facts t here) facts e hit

#print axioms atoms
#print axioms tested
#print axioms justified
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
