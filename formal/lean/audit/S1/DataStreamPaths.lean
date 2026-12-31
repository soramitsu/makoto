import DataStreamOffsets

/-! Bounded relaxation of difference constraints. Each stored cost
    is justified by an actual chain from the requested start. Missing
    paths and exhausted search rounds cannot establish a comparison. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

abbrev Costs := List (Term × Int)

def relax (ds : Costs) (e : Edge) : Costs :=
  match ds.lookup e.src with
  | none => ds
  | some n =>
    if (ds.lookup e.dst).any (· ≤ n+e.cost) then ds
    else (e.dst,n+e.cost)::ds

def search (es : List Edge) : Nat → Costs → Costs
  | 0,ds => ds
  | k+1,ds => search es k (es.foldl relax ds)

def reaches (es : List Edge) (rounds : Nat) (goal : Edge) :=
  decide (0 < rounds) &&
    ((search es rounds [(goal.src,0)]).lookup goal.dst).any (· ≤ goal.cost)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {a b : Term}
    {e : Edge} {es : List Edge} {ds : Costs} {k : Nat}

def Sound (p : Schema.Program) (ρ : Valuation) (a : Term) (ds : Costs) :=
  ∀ t n, ds.lookup t = some n → Edge.Truth p ρ ⟨a,t,n⟩

theorem relaxed (before : Sound p ρ a ds) (fact : e.Truth p ρ) :
    Sound p ρ a (relax ds e) := by
  unfold relax
  split
  · exact before
  rename_i n here
  split
  · exact before
  intro t m found
  rw [List.lookup_cons] at found
  split at found
  · rename_i equal
    cases found
    cases beq_iff_eq.mp equal
    have prev := before e.src n here
    simp only [Edge.Truth] at prev fact ⊢
    omega
  exact before t m found

theorem swept (before : Sound p ρ a ds) (facts : ∀ e ∈ es, e.Truth p ρ) :
    Sound p ρ a (es.foldl relax ds) := by
  induction es generalizing ds with
  | nil => exact before
  | cons e es ih =>
    exact ih (relaxed before (facts e List.mem_cons_self))
      (fun _ mem => facts _ (List.mem_cons_of_mem e mem))

theorem searched (before : Sound p ρ a ds) (facts : ∀ e ∈ es, e.Truth p ρ) :
    Sound p ρ a (search es k ds) := by
  induction k generalizing ds with
  | zero => exact before
  | succ k ih => exact ih (swept before facts)

theorem reached (facts : ∀ e ∈ es, e.Truth p ρ) (ok : reaches es k e = true) : e.Truth p ρ := by
  have start : Sound p ρ e.src [(e.src,0)] := by
    intro x n hit
    rw [List.lookup_cons] at hit
    split at hit <;> try contradiction
    rename_i same
    cases beq_iff_eq.mp same
    cases hit
    simp [Edge.Truth]
  simp only [reaches,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,n,endAt,le⟩ := ok
  have cost := searched start facts _ n endAt
  simp only [Edge.Truth] at cost ⊢
  omega

#print axioms relaxed
#print axioms searched
#print axioms reached
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
