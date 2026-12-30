import HostMixedReceiptSavedBytes
import HostMixedReceiptIndexed

/-! Open the quantified position in the fill loop. Preserve the read
    before a point update, the read after it and the original value
    outside the written region. A final equality uses only two reads. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Subgoals
open NativeProof EvidenceReplay

def within (lo i hi : Term) : Term :=
  .bin .and (.bin .le lo i) (.bin .lt i hi)

def outside (i lo edge : Term) : Term :=
  .bin .or (.bin .lt i lo) (.bin .le edge i)

def rewriteAt (index position newValue after before : Term) : Term :=
  let same := tie position index
  .bin .or (.bin .and same (tie after newValue)) (.bin .and (.not same) (tie after before))

def interval (g : Obligation) : Option Obligation := do
  let h := Contextual.norm (Fields.peel (Fields.peel (Indexed.assumeIndex g)))
  let [a,lo,_,v,_,b,edge] := (g.binders.map (Term.var ∘ Var.name)).take 7 | none
  let .bin .eq (.get _ _ i) rhs := h.claim | none
  let zero := Term.int 0
  let first := alias h 0
  let second := alias h 1
  let third := alias h 2
  let updated := within zero i (.len b)
  let before := within zero i (.len a)
  let outsideNow := outside i lo edge
  let retained := fun y => Term.bin .imp updated (.bin .imp outsideNow (tie first y))
  let fallback := fun (cond t : Term) => Term.bin .or cond (tie t zero)
  let lt := fun x => Term.bin .lt i (.len x)
  if g.binders.length == 8 then
    let .get _ seq idx := rhs | none
    guard (seq == a && idx == i)
    return bag h 2 (h.hyps ++ [retained second,fallback (lt a) second]) (tie first second)
  guard (g.binders.length == 13)
  let written := rhs == v
  unless written do
    let .get _ seq idx := rhs | none
    guard (seq == a && idx == i)
  let prior := if written then [Term.bin .imp (within lo i edge) (tie first v)] else []
  let guards := [retained third,fallback (if written then updated else lt b) first,
    rewriteAt i edge v second first, fallback (if written then before else lt a) third]
  return bag h 3 (h.hyps ++ prior ++ guards) (tie second (if written then v else third))

theorem writeCases [Meaning] {p : Schema.Program} {ρ : Valuation}
    {i j v after before : Term}
    (held : (rewriteAt i j v after before).holds p ρ) :
    (i.val p ρ = j.val p ρ → after.val p ρ = v.val p ρ) ∧
    (i.val p ρ ≠ j.val p ρ → after.val p ρ = before.val p ρ) := by
  simp only [rewriteAt,tie,Term.holdsOr,Term.holdsAnd,Term.holdsNot,Term.holdsEq] at held
  rcases held with ⟨eq,yes⟩ | ⟨ne,no⟩
  · exact ⟨fun _ => yes,fun h => False.elim (h eq.symm)⟩
  exact ⟨fun h => False.elim (ne h.symm),fun _ => no⟩

end Receipts.Subgoals

#print axioms Receipts.Subgoals.writeCases
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
