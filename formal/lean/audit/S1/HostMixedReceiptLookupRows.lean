import HostMixedReceiptLookupRead

/-! Apply the arithmetic conclusion to the actual interpretation of
    options and lookup. A selected index determines the returned value.
    The proof accepts any integer literal list and key in this schema. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Lookup

open Search

def premises (xs : List Int) (k : Int) : List Term :=
  [eq (v 0 (array xs.length)) (literal xs),
   .bin .imp tagV (Search.within idxV),
   .bin .imp tagV (.bin .and (lt idxV (.int xs.length)) (eq el (.int k)))] ++
  (if k ∈ xs then [tagV] else []) ++
  [eq (ref 6) (ref 4),
   .bin .imp tagV (eq (ref 7) idxV),
   eq (ref 8) (ref 4),
   .bin .imp tagV (eq (ref 9) idxV),
   readings xs]
def claim : Option Nat → Term
  | some n => .bin .and tagV (eq idxV (.int n))
  | none => .not tagV

def plan (g : Obligation) (xs : List Int) (k : Int) (w : Option Nat) : Obligation :=
  {g with binders := names xs, hyps := premises xs k, claim := claim w}

variable [Meaning] {p : Schema.Program} {xs : List Int} {k i : Int} {yes : Bool}
    {w : Option Nat} {g : Obligation}

theorem satisfies (real : Result xs k yes i) :
    Agreement.TrueAt p (realize xs yes i) (premises xs k) := by
  intro t mem
  simp only [premises,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((rfl|rfl|rfl) | known) | (rfl|rfl|rfl|rfl|rfl)
  · rw [Search.eq,Term.holdsEq,literalVal]; rfl
  · rw [Term.holdsImp,status]
    exact real.range
  · rw [Term.holdsImp,status]
    exact real.found
  · split at known <;> try contradiction
    rename_i hit
    cases List.mem_singleton.mp known
    exact status.mpr (real.required hit)
  · rfl
  · intro _; rfl
  · rfl
  · intro _; rfl
  exact readCase

theorem conclusion (ok : (claim w).holds p (realize xs yes i)) :
    answer yes i = (Search.reply w).val p (realize xs yes i) := by
  cases w with
  | none =>
    rw [claim,Term.holdsNot,status] at ok
    cases yes <;> first | contradiction | rfl
  | some n =>
    rw [claim,Term.holdsAnd,status] at ok
    obtain ⟨rfl,eq⟩ := ok
    change Image.int i = Image.int n at eq
    change Image.node .some [Image.int i] = Image.node .some [Image.int n]
    rw [eq]

theorem stable (w : Option Nat) (ρ σ : Valuation) :
    (Search.reply w).val p ρ = (Search.reply w).val p σ := by
  cases w <;> rfl

theorem projected (carrier : ∃ v ∈ g.binders, v.id = 1 ∧ v.ty = opt)
    (rows : ∀ h ∈ Search.request xs k, h ∈ g.hyps)
    (target : g.claim = Search.eq (o 3) (Search.reply w))
    (ok : (plan g xs k w).Valid p) : g.Valid p := by
  intro ρ fit known
  obtain ⟨x,mem,id,ty⟩ := carrier
  have actual := fit x mem
  rw [Var.name,id,ty] at actual
  obtain ⟨yes,i,out,result⟩ := responses actual (xs := xs) (k := k)
    (fun h seen => known _ (rows h seen))
  have good := ok (realize xs yes i) (typed _ _ _) (satisfies result)
  rw [target,Search.eq,Term.holdsEq,out,conclusion good]
  exact stable w _ _

end Receipts.Lookup

#print axioms Receipts.Lookup.satisfies
#print axioms Receipts.Lookup.conclusion
#print axioms Receipts.Lookup.stable
#print axioms Receipts.Lookup.projected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
