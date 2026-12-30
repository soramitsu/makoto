import DataArithmeticExpandWords

/-! Try checked definition expansion below comparisons. Reuse the
    existing method only after a change to the conclusion. All assumptions,
    binder types and result positions are unchanged. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Expansion
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Carriers.Live

def check (fuel rounds : Nat) (p : Schema.Program) (g : Obligation) : Bool :=
  let t := statement p g.claim
  word (fuel+rounds) g.binders g.hyps t ||
    (decide (t ≠ g.claim) && (Instances.method fuel rounds).solve p (.obligation {g with claim := t}))

variable {p : Schema.Program} {c : Claim} {t : Packet} {g : Obligation} {i fuel n : Nat}

theorem checked [m : Meaning] (facts : Follows p m) (ok : check fuel n p g = true) :
    g.Valid p := by
  intro ρ typed hs
  apply (equivalent facts g.claim).mp
  rcases Bool.or_eq_true_iff.mp ok with direct | earlier
  · exact wordHolds typed hs direct
  have good : Obligation.Valid p {g with claim := statement p g.claim} :=
    (Instances.method fuel n).sound (c := .obligation {g with claim := statement p g.claim})
      facts (Bool.and_eq_true_iff.mp earlier).2
  exact good ρ typed hs

def method (fuel rounds : Nat) : Method where
  solve p c := (Instances.method fuel rounds).solve p c || check fuel rounds p (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | fresh
    · exact (Instances.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (checked facts fresh)

theorem retains (ok : (Instances.method fuel n).solve p c = true) :
    (method fuel n).solve p c = true :=
  Bool.or_eq_true_iff.mpr (.inl ok)

theorem frontier :
    work (method fuel n) p t =
      (work (Instances.method fuel n) p t).filter
        (fun q => !check fuel n p (Receipts.dutyOf (weaken q.1))) := by
  simp only [work,method,List.filter_filter,Bool.not_or,Bool.and_comm]

theorem reduces (left : (c,i) ∈ work (method fuel n) p t) :
    (c,i) ∈ work (equations fuel) p t := by
  rw [frontier] at left
  exact Instances.reduces (List.mem_filter.mp left).1

theorem publicOnly (ok : Instances.localLaws p t = true) (left : (c,i) ∈ work (method fuel n) p t) :
    (published t)[i]? = some c := by
  rw [frontier] at left
  exact Instances.publicOnly ok (List.mem_filter.mp left).1

#print axioms checked
#print axioms retains
#print axioms frontier
#print axioms reduces
#print axioms publicOnly
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Expansion
