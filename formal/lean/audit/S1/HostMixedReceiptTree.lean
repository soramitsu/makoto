import HostMixedReceiptModeled
import HostWorkspace

/-! Use the complete preorder step list to select a checked workspace
    postcondition. Every accepted recipe proves the unsplit original
    claim, including both alternatives of any guard and all introduced
    conjuncts. The premise index must point to that guard in the original
    context. No prefix of a proof plan consumes the remaining leaves. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Visit
open NativeProof EvidenceReplay EvidenceSource WorkspaceRows

def branches (g : Obligation) (i : BitVec 16) : Bool :=
  let test := v 8 bool
  decide (g.hyps[i.toNat]? = some
    (.bin .or (.bin .eq test .yes) (.bin .eq test .no)))

def recipes (g : Obligation) : List EvidenceSource.Step → List Recipe
  | [.premise i,.«by» .frames,.«by» .bounds] =>
    if branches g i then [r6_41] else []
  | [.intro,.«by» .focused] => [r6_42]
  | [.premise i,.«by» .recursive,.condition 0,.«by» .integerRelations,.recurrence,.«by» .recursive] =>
    if branches g i then [r6_43] else []
  | [.intro,.premise i,.«by» .thin,.«by» .frames] =>
    if branches g i then [r6_44] else []
  | [.intro,.«by» .frames] => [r6_45]
  | [.intro,.«by» .integerRelations,.«by» .frames] =>
    [r6_46,r6_47,r6_48,r6_49,r6_50,r6_51]
  | _ => []

def admitted (p : Schema.Program) (g : Obligation) (steps : List EvidenceSource.Step) : Bool :=
  WorkspaceModel.recognized p && (recipes g steps).any fun r => WorkspaceRows.check r g

theorem valid [m : Meaning] {p : Schema.Program} {g : Obligation} {steps : List EvidenceSource.Step}
    (eqs : Raw.Full.Goal.Follows p m) (ok : admitted p g steps = true) : g.Valid p := by
  simp only [admitted,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨defs,r,_,matchGoal⟩ := ok
  exact WorkspaceRows.valid (WorkspaceModel.Body.equations defs eqs) matchGoal

abbrev Tail := Obligation → Option (List Matrix)
/-- Only the constant -1 contributes to these leaves. The remaining
    columns have coefficient zero. Keep the observed sparse widths of
    the workspace projections in traversal order, including the two
    different widths of the recursive definition's zero and step cases.
    The validity proof checks the complete statement independently. -/
def widths : List EvidenceSource.Step → List Nat
  | [.premise _,.«by» .frames,.«by» .bounds] => [7,0]
  | [.intro,.«by» .focused] => [11]
  | [.premise _,.«by» .recursive,.condition 0,.«by» .integerRelations,.recurrence,.«by» .recursive] =>
    [12,0,52]
  | [.intro,.«by» .frames] => [14]
  | [.intro,.«by» .integerRelations,.«by» .frames] => [0,12]
  | _ => []

def constant (width : Nat) : Matrix := [(-1) :: List.replicate width 0]


def route (tail : Tail) : Regenerate (Schema.Program × Obligation) where
  tree := fun (p,g) steps _ =>
    if admitted p g steps then
      if steps.contains (.«by» .thin) then tail g else some ((widths steps).map constant)
    else none
  leaf := fun _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none

def replay (tail : Tail) (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c => decide (c.translation = .tree) &&
    decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical (route tail)
      Consequences.kernel c.toExpected (p,dutyOf g) raw = some ())

theorem selected {p : Schema.Program} {g : Obligation} {c : Cert} {ms : List Matrix} {tail : Tail}
    (tag : c.translation = .tree) (h : regen (route tail) (p,g) c = some ms) :
    admitted p g c.steps = true := by
  simp only [regen,tag,EvidenceSource.kind,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,ok⟩ := h
  split at ok
  · assumption
  contradiction

theorem certified {p : Schema.Program} {raw : Bytes} {g : Ukehi.Claim} {tail : Tail}
    (yes : replay tail p raw g = true) :
    ∃ c ms, c.translation = .tree ∧
      Accepted EvidenceRead.read EvidenceWire.canonical (route tail) Consequences.kernel c.toExpected
        (p,dutyOf g) raw c ms ∧ admitted p (dutyOf g) c.steps = true := by
  simp only [replay,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨c,read,tag,pass⟩ := yes
  obtain ⟨r,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  have eq : c = r := Option.some.inj (read.symm.trans success.decoded)
  subst r
  exact ⟨c,ms,tag,success,selected tag success.regenerated⟩

def checked (tail : Tail) : Modeled where
  check := replay tail
  sound := by
    intro p raw g yes m eqs
    letI : Meaning := m
    obtain ⟨_,_,_,_,hit⟩ := certified yes
    exact asDuty.mp (valid eqs hit)

end Receipts.Visit

#print axioms Receipts.Visit.valid
#print axioms Receipts.Visit.certified
#print axioms Receipts.Visit.checked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
