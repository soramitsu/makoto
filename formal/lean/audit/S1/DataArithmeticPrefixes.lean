import DataArithmeticGuarded

/-! Derive slice length only after establishing the two endpoints
    and the original length. Resolve a disjunction only by excluding an arm. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def parts : Term → List Term
  | .bin _ a b => parts a ++ parts b
  | .len a => parts a
  | .not a => parts a
  | .part a b c => [.part a b c]
  | _ => []

def lengthEdge (es : Edges) (n : Nat) : Term → List Term
  | .part src lo hi =>
    if path es n (.int 0) lo 0 && path es n lo hi 0 && path es n hi (.len src) 0
    then [amount (.part src lo hi) lo hi] else []
  | _ => []

def otherArm (es : Edges) (n : Nat) : Term → List Term
  | .bin .or a b =>
    if boolean es n false a then Receipts.Intervals.pieces b
    else if boolean es n false b then Receipts.Intervals.pieces a
    else []
  | _ => []

def measure (n : Nat) (g : Obligation) : Obligation :=
  let es := Ranges.network (additional g)
  let ts := ((g.claim :: g.hyps).flatMap parts).eraseDups
  {g with hyps := g.hyps ++ ts.flatMap (lengthEdge es n) ++ g.hyps.flatMap (otherArm es n)}

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation}
    {es : Edges} {n : Nat} {t : Term}

theorem lengthKnown (known : Ordered p ρ es) (t : Term) :
    Receipts.Agreement.TrueAt p ρ (lengthEdge es n t) := by
  intro h mem
  unfold lengthEdge at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  rename_i ok
  obtain rfl := List.mem_singleton.mp mem
  simp only [Bool.and_eq_true] at ok
  have lo := along known ok.1.1
  have order := along known ok.1.2
  have hi := along known ok.2
  simp only [Term.valInt,Term.valLen,Image.numInt] at lo hi
  simp only [amount,Term.holdsEq,Term.valLen,Term.valPart,Image.childrenNode,slice,
    List.length_take,List.length_drop,Term.valBin,numeric]
  congr 1
  omega

theorem otherTrue (known : Ordered p ρ es) (yes : t.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (otherArm es n t) := by
  unfold otherArm
  split
  · rw [Term.holdsOr] at yes
    split
    · rename_i no
      exact Receipts.Intervals.implied
        (yes.resolve_left fun h => Bool.false_ne_true ((polar known no).mp h))
    split
    · rename_i no
      exact Receipts.Intervals.implied
        (yes.resolve_right fun h => Bool.false_ne_true ((polar known no).mp h))
    exact fun _ m => by cases m
  exact fun _ m => by cases m

theorem measured (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (measure n g).hyps := by
  have edges := Ranges.justified (introduced (g := g) facts)
  intro h mem
  rcases List.mem_append.mp mem with first | new
  · rcases List.mem_append.mp first with old | size
    · exact facts _ old
    obtain ⟨t,_,hit⟩ := List.mem_flatMap.mp size
    exact lengthKnown edges t h hit
  obtain ⟨t,prior,hit⟩ := List.mem_flatMap.mp new
  exact otherTrue edges (facts t prior) h hit

#print axioms lengthKnown
#print axioms otherTrue
#print axioms measured
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
