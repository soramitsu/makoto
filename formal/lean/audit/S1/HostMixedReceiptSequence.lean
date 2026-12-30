import HostMixedReceiptSource

/-! Expand the measured sequence fragment used by native_proof/lower.rs.
    A list literal contributes its actual number of elements, regardless
    of what the elements mean. A point replacement has the original
    length at every integer index, including out-of-range indices. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Sequences

def measure : Term → Term
  | .node ty .list xs =>
      match parts xs with
      | some vs => .int vs.length
      | none => .len (.node ty .list xs)
  | .fill n _ => .int n
  | .set _ a _ _ => measure a
  | t => .len t

def simplify : Term → Term
  | .len t => measure t
  | .bin op a b => .bin op (simplify a) (simplify b)
  | .test k t => .test k (simplify t)
  | .not t => .not (simplify t)
  | .neg t => .neg (simplify t)
  | t => t

def concrete : Term → Bool
  | .node _ .list _ | .fill .. | .set .. => true
  | _ => false

def related (a b : Term) : Bool :=
  (concrete a && (concrete b || Lengths.sequenceInput b)) ||
  (concrete b && Lengths.sequenceInput a)

def premise : Term → Term
  | .bin .eq a b =>
    if related a b then .bin .eq (measure a) (measure b)
    else simplify (.bin .eq a b)
  | t => simplify t

def question (g : Obligation) : Obligation :=
  {g with claim := simplify g.claim, hyps := g.hyps.map premise}

variable [Meaning] {p : Schema.Program} {ρ : Valuation}

theorem listLength (vs : List Term) :
    ((vs.foldr Term.cons .nil).val p ρ).children.length = vs.length := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem measured (t : Term) :
    (measure t).sem p ρ = (.int (t.val p ρ).children.length,False) := by
  induction t <;> try rfl
  case node ty l xs _ =>
    cases l <;> try rfl
    rw [measure]
    cases h : parts xs with
    | none => rfl
    | some vs =>
      rw [← unpacked h,Term.valNode,Image.childrenNode,listLength]
      rfl
  case fill n a _ => simp only [measure,Term.valFill,Image.childrenNode,List.length_replicate]; rfl
  case set k a i v ih _ _ =>
    rw [measure,ih,Term.valSet,Image.childrenNode]
    unfold Raw.Full.Goal.replace
    split <;> simp

theorem exactTerm (t : Term) : (simplify t).sem p ρ = t.sem p ρ := by
  induction t <;> try rfl
  case len a _ => exact measured a
  case bin op a b ha hb => simp only [simplify,Term.sem,ha,hb]
  case test b a ih => simp only [simplify,Term.sem,ih]
  case not a ih => simp only [simplify,Term.sem,ih]
  case neg a ih => simp only [simplify,Term.sem,ih]

theorem exactClaim (t : Term) : (simplify t).holds p ρ ↔ t.holds p ρ := by
  unfold Term.holds
  rw [exactTerm]

theorem required {t : Term} (yes : t.holds p ρ) : (premise t).holds p ρ := by
  unfold premise
  split
  · split
    · simp only [Term.holdsEq] at yes ⊢
      unfold Term.val
      rw [measured,measured,yes]
    exact (exactClaim _).mpr yes
  exact (exactClaim _).mpr yes

theorem justified {g : Obligation} (ok : (question g).Valid p) : g.Valid p := by
  intro ρ bound hyps
  apply (exactClaim _).mp
  apply ok ρ bound
  intro h mem
  obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem
  exact required (hyps a inside)

end Receipts.Sequences

#print axioms Receipts.Sequences.listLength
#print axioms Receipts.Sequences.measured
#print axioms Receipts.Sequences.exactTerm
#print axioms Receipts.Sequences.exactClaim
#print axioms Receipts.Sequences.required
#print axioms Receipts.Sequences.justified
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
