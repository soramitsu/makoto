import HostMixedReceiptGrounded
import HostEchoServeProof
import HostGuardRows
import HostFilesMainRows
import HostSignRules
import HostServeRules
import HostUpgradeRules

/-! Apply the service rules directly to a decoded goal. Selection
    compares the original conclusion and checks every premise of
    the chosen rule. No ordering assumptions on package IDs are used. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Contextual

open HostReserve.VC.Package


def windows : List WindowRows.Rule :=
  SignRows.rules ++ UpgradeRows.rules ++ ServeRows.rules

def service (g : Obligation) : Bool :=
  FilesMainRows.accepts g || EchoServeRows.accepts g ||
    GuardRows.accepts GuardRows.echo g || windows.any (WindowRows.applies g)

theorem trueRule {r : WindowRows.Rule} (mem : r ∈ windows) : WindowRows.Valid r := by
  simp only [windows,List.mem_append] at mem
  rcases mem with (sign | upgrade) | serve
  · exact SignRows.justified sign
  · exact UpgradeRows.justified upgrade
  exact ServeRows.justified serve

theorem fromService [Meaning] {p : Schema.Program} {g : Obligation}
    (yes : service g = true) : g.Valid p := by
  simp only [service,Bool.or_eq_true,List.any_eq_true] at yes
  rcases yes with ((files | echo) | guard) | ⟨r,mem,ok⟩
  · exact FilesMainRows.valid files
  · exact EchoServeRows.valid echo
  · exact GuardRows.valid guard
  simp only [WindowRows.applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  intro ρ _ hyps
  rw [← ok.1]
  exact trueRule mem p ρ fun h hmem => hyps _ (ok.2 h hmem)

def statement (p : Schema.Program) (g : Ukehi.Claim) : Bool :=
  Grounded.statement p g || (Laws.modeled p id && service (dutyOf g))

theorem semantic {p : Schema.Program} {g : Ukehi.Claim} (yes : statement p g = true) :
    (∃ m, Raw.Full.Goal.Follows p m) ∧ ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  simp only [statement,Bool.or_eq_true,Bool.and_eq_true] at yes
  rcases yes with prev | ⟨model,row⟩
  · exact Grounded.semantic prev
  refine ⟨Laws.existsMeaning model,?_⟩
  intro m _
  letI : Meaning := m
  exact asDuty.mp (fromService row)

end Receipts.Contextual

#print axioms Receipts.Contextual.trueRule
#print axioms Receipts.Contextual.fromService
#print axioms Receipts.Contextual.semantic
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
