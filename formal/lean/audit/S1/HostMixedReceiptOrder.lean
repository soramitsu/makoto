import HostMixedReceiptAgreement

/-! Alternative projection for direct arithmetic replay, guided by
    crates/kamotsu/src/native_proof/lower.rs. Visit the claim before
    premises when collecting length facts. Each fact follows from
    the actual list length, even for mathematical sequences. Skip
    premises containing unsupported division or replication. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Order

open NativeProof

def supported : Term → Bool
  | .bin .div _ _ | .bin .mod _ _ | .bin .tdiv _ _ | .bin .tmod _ _ | .fill .. => false
  | .bin _ a b => supported a && supported b
  | .neg a | .len a | .test _ a | .not a => supported a
  | _ => true

def listTy : Schema.Ty → Bool
  | .Seq .. => true
  | t => Lengths.sequence t

def signFor (xs : List Var) (name : Raw.Full.Goal.Name) : Option Term :=
  ((xs.zipIdx.find? (fun item => decide (item.1.name = name))).filter
    (fun item => listTy item.1.ty)).map Lengths.sign

def rank (g : Obligation) : List Term :=
  (((g.claim :: g.hyps).flatMap Term.free).eraseDups.filterMap (signFor g.binders)).reverse

def ranked (g : Obligation) : Option Obligation := do
  let h := Sequences.question {g with hyps := g.hyps.filter supported}
  let c ← Lengths.rewrite g.binders h.claim
  let kept := h.hyps.filterMap (Lengths.choosePremise g.binders)
  return {g with binders := g.binders.zipIdx.map Lengths.shift, hyps := rank g ++ kept, claim := c}

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g h : Obligation}

theorem natural {t : Term} (mem : t ∈ rank g) :
    t.holds p (Lengths.project g.binders ρ) := by
  obtain ⟨_,_,fact⟩ := List.mem_filterMap.mp (List.mem_reverse.mp mem)
  unfold signFor at fact
  obtain ⟨⟨x,i⟩,got,rfl⟩ := Option.map_eq_some_iff.mp fact
  have pos := List.mk_mem_zipIdx_iff_getElem?.mp
    (List.mem_of_find?_eq_some (Option.filter_eq_some_iff.mp got).1)
  simp only [Lengths.sign,Term.holdsLe,Term.valInt,Term.valVar,Lengths.odd pos,Image.numInt]
  exact Int.natCast_nonneg _

theorem transferred (made : ranked g = some h) (yes : h.Valid p) : g.Valid p := by
  simp only [ranked,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
  obtain ⟨c,claim,rfl⟩ := made
  intro ρ bound hyps
  have goal : c.holds p (Lengths.project g.binders ρ) := by
    refine yes (Lengths.project g.binders ρ) (Lengths.all bound) ?_
    intro t mem
    rcases List.mem_append.mp mem with sign | kept
    · exact natural sign
    obtain ⟨old,was,pick⟩ := List.mem_filterMap.mp kept
    obtain ⟨raw,orig,rfl⟩ := List.mem_map.mp was
    exact Lengths.chosen pick (Sequences.required (hyps _ (List.mem_filter.mp orig).1))
  unfold Term.holds at goal
  rw [Lengths.preserved claim] at goal
  exact (Sequences.exactClaim _).mp goal

end Receipts.Order

#print axioms Receipts.Order.natural
#print axioms Receipts.Order.transferred
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
