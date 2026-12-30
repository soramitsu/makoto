import HostMixedReceiptLimits

/-! Congruence in the value positions of comparisons. Specification
    calls use a single meaning for equal arguments, even when their
    bodies are unavailable. A value equality does not rewrite a predicate,
    nor may it cross the scope of a binder. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Agreement

def normal (hs : List Term) : Term → Term
  | .var x => Limits.lookupValue (.var x) hs
  | .len a => Limits.lookupValue (.len (normal hs a)) hs
  | .get ty a i => Limits.lookupValue (.get ty (normal hs a) (normal hs i)) hs
  | .field ty k a => Limits.lookupValue (.field ty k (normal hs a)) hs
  | .app k args => Limits.lookupValue (.app k (normal hs args)) hs
  | .cons a b => .cons (normal hs a) (normal hs b)
  | .node ty l xs => .node ty l (normal hs xs)
  | .bin op a b => .bin op (normal hs a) (normal hs b)
  | .neg a => .neg (normal hs a)
  | t => t

def formula (hs : List Term) : Term → Term
  | .bin .and a b => .bin .and (formula hs a) (formula hs b)
  | .bin .or a b => .bin .or (formula hs a) (formula hs b)
  | .bin .imp a b => .bin .imp (formula hs a) (formula hs b)
  | .bin .iff a b => .bin .iff (formula hs a) (formula hs b)
  | .not a => .not (formula hs a)
  | .bin op a b => .bin op (normal hs a) (normal hs b)
  | t => t

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}

theorem sameValue (facts : ∀ h ∈ hs, h.holds p ρ) (t : Term) :
    (normal hs t).val p ρ = t.val p ρ := by
  induction t <;> try rfl
  all_goals simp [normal,Limits.found facts,Term.valApp, *]

theorem sameTruth (facts : ∀ h ∈ hs, h.holds p ρ) (t : Term) :
    (formula hs t).holds p ρ ↔ t.holds p ρ := by
  induction t <;> try rfl
  case not a ih => simp [formula,ih]
  case bin op a b ih jh =>
    cases op <;> simp [formula,sameValue facts,ih,jh] <;> rfl

end Receipts.Agreement

#print axioms Receipts.Agreement.sameValue
#print axioms Receipts.Agreement.sameTruth
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
