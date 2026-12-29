import HostMixedReceiptUniversal

/-! Select the absent arm only when the actual subject is known
    from an earlier positive equality and both patterns inspect it. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Indexed

def absent (g : Obligation) : Obligation :=
  match g.claim with
  | .pick (.Option ty) (some 1) _ x _
      (.pick (.Option ky) (some 0) none y b _) =>
    if ty = ky ∧ x = y ∧ Term.bin .eq x (.node (.Option ty) .none .nil) ∈ g.hyps then
      {g with claim := b}
    else g
  | _ => g

theorem original [Meaning] {p : Schema.Program} {g : Obligation}
    (ok : (absent g).Valid p) : g.Valid p := by
  unfold absent at ok
  split at ok <;> try exact ok
  rename_i ty k x a ky y b rest hit
  split at ok <;> try exact ok
  rename_i yes
  obtain ⟨rfl,rfl,mem⟩ := yes
  intro ρ typed hyps
  have out := hyps _ mem
  simp only [Term.holdsEq,Term.valNode,Term.valNil,Image.childrenNode] at out
  rw [hit,Term.holdsPick,out]
  simp only [tagged,Option.all_some,Term.holdsPick,out]
  exact ok ρ typed hyps

end Receipts.Indexed

#print axioms Receipts.Indexed.original
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
