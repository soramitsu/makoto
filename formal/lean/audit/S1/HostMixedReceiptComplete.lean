import HostMixedReceiptByteReplay
import HostMixedReceiptIndexed
import HostMixedReceiptEchoPlan
import HostMixedReceiptLookup
import HostMixedReceiptOrderedReplay

/-! Check every position in the decoded document. For service rows
    of version two, this eliminates the remaining public premise of
    Ordered for any meaning satisfying the decoded equations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Subgoals
open NativeProof EvidenceReplay

def more : Modeled :=
  (((((joined.add ContextPlan.joined).add Indexed.joined).add Absence.joined).add
    Lookup.joined).add EchoPlan.joined).add OrderedReads.joined

def onlyContext : Modeled where
  check p raw g := (EvidenceRead.read raw).any fun c =>
    decide (c.translation = .contextual ∧ c.weights ≠ [[1]]) && more.check p raw g
  sound := by
    intro p raw g ok
    obtain ⟨_,_,hit⟩ := (Option.any_eq_true ..).mp ok
    exact more.sound ((Bool.and_eq_true ..).mp hit).2

def total := Focus.combined.add onlyContext

variable {bs observer base : Bytes} {d : Document} {p : Schema.Program}
    {t : Packet} {ls : List Ukehi.Line} {rows : List Bytes} {profile : String}
    {cs : List EvidenceReplay.Cert}

theorem preserved {raw : Bytes} {g : Ukehi.Claim}
    (hit : Focus.combined.run p raw g = true) : total.run p raw g = true := by
  simp only [total,Modeled.run,Modeled.add,Bool.or_eq_true] at *
  exact hit.imp_right Or.inl

def complete (p : Schema.Program) (rows : List Bytes) (d : Document) (ls : List Ukehi.Line) : Bool :=
  (List.range d.goals.length).all (total.accepts p rows ls)

theorem answered (done : complete p rows d ls = true) {i : Nat} {q : Observed}
    (atGoal : d.goals[i]? = some q) : total.accepts p rows ls i = true := by
  apply List.all_eq_true.mp done i
  exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp atGoal).choose

theorem closed [m : Meaning] (done : complete p rows d ls = true) :
    total.Open p rows d ls := by
  intro i q atGoal pending
  rw [answered done atGoal] at pending
  contradiction

theorem privateOnly [m : Meaning] (eqs : Raw.Full.Goal.Follows p m)
    (ok : audit bs observer = some (d,p,t,ls)) (recorded : receive d profile base rows = some cs)
    (done : complete p rows d ls = true) :
    Ordered p t ↔ ∀ g ∈ extra t, g.Valid p := by
  rw [total.remaining eqs ok recorded, and_iff_right (closed done)]

theorem allServices [m : Meaning] (eqs : Raw.Full.Goal.Follows p m)
    (ok : audit bs observer = some (d,p,t,ls)) (recorded : receive d profile base rows = some cs)
    (v : version d = .two) (done : complete p rows d ls = true) : Ordered p t :=
  (total.services eqs ok recorded v).mpr (closed done)

end Receipts.Subgoals

#print axioms Receipts.Subgoals.more
#print axioms Receipts.Subgoals.onlyContext
#print axioms Receipts.Subgoals.preserved
#print axioms Receipts.Subgoals.answered
#print axioms Receipts.Subgoals.closed
#print axioms Receipts.Subgoals.privateOnly
#print axioms Receipts.Subgoals.allServices
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
