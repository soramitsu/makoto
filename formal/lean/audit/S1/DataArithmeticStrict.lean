import DataArithmeticMethod
import HostMixedReceiptLayout

/-! A failed data equality sharpens a weak numeric bound only
    for two established integer values. Inspect the active carrier list. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Ranges

def scalar (vs : List Var) (a : Term) :=
  integer a || vs.any (fun v => Receipts.Fields.scalar v.ty && (.var v.name : Term) == a)

def strict (vs : List Var) (hs : List Term) (es : Edges) (n : Nat) : Term → Edges
  | .bin .eq x (.test _ (.bin .eq a b)) =>
    if hs.any (support x false) && scalar vs a && scalar vs b then
      if path es n a b 0 then [Ranges.edge a b (-1)]
      else if path es n b a 0 then [Ranges.edge b a (-1)]
      else []
    else []
  | _ => []

def tighten (es : Edges) (n : Nat) (g : Obligation) :=
  es ++ g.hyps.flatMap (strict g.binders g.hyps es n)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {es : Edges} {n : Nat}
    {vs : List Var} {hs : List Term} {t : Term} {g : Obligation}

omit [Meaning] in
theorem mathImage {d : Image} (typed : Fit p false .MathInt d) : d = .int d.num := by
  cases typed
  rfl

theorem scalarImage (typed : Receipts.Fields.Appropriate p ρ vs)
    (ok : scalar vs t = true) : t.val p ρ = .int (t.val p ρ).num := by
  simp only [scalar,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with direct | ⟨v,mem,numeric,rfl⟩
  · exact numericImage direct
  exact mathImage (Receipts.Fields.numeric (typed v mem) numeric)

theorem strictTrue (typed : Receipts.Fields.Appropriate p ρ vs)
    (facts : Receipts.Agreement.TrueAt p ρ hs) (known : Ordered p ρ es)
    (yes : t.holds p ρ) : Ordered p ρ (strict vs hs es n t) := by
  intro e mem
  unfold strict at mem
  split at mem <;> try contradiction
  rename_i x q a b
  split at mem <;> try contradiction
  rename_i pass
  simp only [Bool.and_eq_true] at pass
  obtain ⟨⟨off,l⟩,r⟩ := pass
  have test := Ranges.tested off yes facts
  have ne : (a.val p ρ).num ≠ (b.val p ρ).num := by
    intro eq
    apply Bool.false_ne_true
    apply test.mp
    rw [Term.holdsEq,scalarImage typed l,scalarImage typed r,eq]
  split at mem
  · rename_i le
    have weak := along known le
    obtain rfl := List.mem_singleton.mp mem
    rw [edgeTruth]
    omega
  split at mem <;> try contradiction
  rename_i le
  have weak := along known le
  obtain rfl := List.mem_singleton.mp mem
  rw [edgeTruth]
  omega

theorem tightened (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (facts : Receipts.Agreement.TrueAt p ρ g.hyps) (known : Ordered p ρ es) :
    Ordered p ρ (tighten es n g) := by
  intro e mem
  rcases List.mem_append.mp mem with first | extra
  · exact known e first
  obtain ⟨t,source,used⟩ := List.mem_flatMap.mp extra
  exact strictTrue typed facts known (facts t source) e used

#print axioms mathImage
#print axioms scalarImage
#print axioms strictTrue
#print axioms tightened
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
