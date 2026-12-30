import DataArithmeticApart

/-! Follow bounded value aliases through ordinary expressions,
    then add the proven read equalities and store lengths to the context. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ReadAlias
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def advance (vs : List Var) (hs : List Term) (es : Edges) (n : Nat) (t : Term) :=
  skip vs hs (Splicing.writeValue es n (Receipts.Agreement.normal hs t))

def lower (vs : List Var) (hs : List Term) (es : Edges) (n : Nat) : Nat → Term → Term
  | 0,t => t
  | k+1,.bin op a b => .bin op (lower vs hs es n k a) (lower vs hs es n k b)
  | k+1,t =>
    let next := advance vs hs es n t
    if t == next then t else lower vs hs es n k next

def links (vs : List Var) (hs : List Term) (es : Edges) (n : Nat) : Term → List Term
  | .bin .eq a (.get ty b i) =>
    [.bin .eq a (lower vs hs es n 5 (.get ty b i))]
  | .bin .eq a (.set _ b _ _) => [.bin .eq (.len a) (.len b)]
  | _ => []

def extend (n : Nat) (g : Obligation) : Obligation :=
  let es := Ranges.network (additional g)
  {g with hyps := g.hyps ++ g.hyps.flatMap (links g.binders g.hyps es n)}

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
    {vs : List Var} {hs : List Term} {es : Edges} {g : Obligation}
    {n : Nat} {t : Term}

theorem advanced (typed : Receipts.Fields.Appropriate p ρ vs)
    (facts : Receipts.Agreement.TrueAt p ρ hs) (known : Ordered p ρ es) (t : Term) :
    (advance vs hs es n t).val p ρ = t.val p ρ := by
  unfold advance
  rw [unaffected typed facts,Splicing.writeValueSame known,Receipts.Agreement.sameValue facts]

theorem lowered (typed : Receipts.Fields.Appropriate p ρ vs)
    (facts : Receipts.Agreement.TrueAt p ρ hs) (known : Ordered p ρ es) (k : Nat) (t : Term) :
    (lower vs hs es n k t).val p ρ = t.val p ρ := by
  fun_induction lower vs hs es n k t
  · rfl
  · rename_i left right
    simp only [Term.valBin,left,right]
  · rfl
  · rename_i ih
    rw [ih]
    exact advanced typed facts known _

theorem linked (typed : Receipts.Fields.Appropriate p ρ vs)
    (facts : Receipts.Agreement.TrueAt p ρ hs) (known : Ordered p ρ es)
    (yes : t.holds p ρ) : Receipts.Agreement.TrueAt p ρ (links vs hs es n t) := by
  intro h mem
  unfold links at mem
  split at mem <;> try contradiction
  · obtain rfl := List.mem_singleton.mp mem
    rw [Term.holdsEq,lowered typed facts known]
    exact yes
  obtain rfl := List.mem_singleton.mp mem
  simp only [Term.holdsEq,Term.valLen,Term.holdsEq.mp yes,Term.valSet,Image.childrenNode]
  unfold Goal.replace
  split <;> simp

theorem extended (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (extend n g).hyps := by
  intro h mem
  rcases List.mem_append.mp mem with old | fresh
  · exact facts _ old
  obtain ⟨a,known,hit⟩ := List.mem_flatMap.mp fresh
  exact linked typed facts (Ranges.justified (introduced (g := g) facts)) (facts a known) _ hit

#print axioms advanced
#print axioms lowered
#print axioms linked
#print axioms extended
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ReadAlias
