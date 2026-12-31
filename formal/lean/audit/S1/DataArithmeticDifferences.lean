import DataArithmeticOrder

/-! If a ≤ b − c then a + c ≤ b, and the same holds strictly.
    Search only sums and differences mentioned by the goal or a premise. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Ranges

def sums : Term → List (Term × Term)
  | .bin .add a b => [(a,b),(b,a)]
  | .bin _ a b => sums a ++ sums b
  | .not a => sums a
  | _ => []

def differences : Term → List (Term × Term)
  | .bin .sub b c => [(b,c)]
  | .bin _ a b => differences a ++ differences b
  | .not a => differences a
  | _ => []

def combine (es : Edges) (n : Nat) (a b c : Term) : Edges :=
  if path es n a (.bin .sub b c) (-1) then [Ranges.edge (.bin .add a c) b (-1)]
  else if path es n a (.bin .sub b c) 0 then [Ranges.edge (.bin .add a c) b 0]
  else []

def raise (es : Edges) (n : Nat) (s : List (Term × Term)) (b c : Term) : Edges :=
  let base := if path es n (.int 0) c 0 then [Ranges.edge (.bin .sub b c) b 0] else []
  base ++ (s.filter fun pair => pair.2 == c).flatMap (fun pair => combine es n pair.1 b c)

def strengthen (es : Edges) (n : Nat) (g : Obligation) : Edges :=
  let ts := g.claim :: g.hyps
  let s := (ts.flatMap sums).eraseDups
  let d := (ts.flatMap differences).eraseDups
  es ++ d.flatMap (fun pair => raise es n s pair.1 pair.2)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation} {es : Edges}
    {a b c : Term} {n : Nat} {s : List (Term × Term)}

theorem combined (known : Ordered p ρ es) : Ordered p ρ (combine es n a b c) := by
  intro e mem
  unfold combine at mem
  split at mem
  · rename_i ok
    obtain rfl := List.mem_singleton.mp mem
    have h := along known ok
    rw [edgeTruth]
    simp only [Term.valBin,Image.numInt,numeric] at *
    omega
  split at mem <;> try contradiction
  rename_i ok
  obtain rfl := List.mem_singleton.mp mem
  have h := along known ok
  rw [edgeTruth]
  simp only [Term.valBin,Image.numInt,numeric] at *
  omega

theorem raised (known : Ordered p ρ es) : Ordered p ρ (raise es n s b c) := by
  intro e mem
  rcases List.mem_append.mp mem with base|new
  · split at base <;> try contradiction
    rename_i ok
    obtain rfl := List.mem_singleton.mp base
    have h := along known ok
    rw [edgeTruth]
    simp only [Term.valBin,Term.valInt,Image.numInt,numeric] at *
    omega
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp new
  exact combined known e hit

theorem strengthened (known : Ordered p ρ es) : Ordered p ρ (strengthen es n g) := by
  intro e mem
  rcases List.mem_append.mp mem with base|new
  · exact known e base
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp new
  exact raised known e hit

#print axioms combined
#print axioms raised
#print axioms strengthened
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
