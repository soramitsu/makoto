import HostMixedReceiptSampleBounds

/-! Retain the exact statement, including every predicate and
    hypothesis. Extend only with fresh integer binders. Select the
    list arguments from quantified facts in the given order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Reads
open NativeProof EvidenceReplay
def lists (g : Obligation) : List Term :=
  let used := g.hyps.flatMap (fun t => match t with
    | .all .. => t.free
    | _ => [])
  let refs := used.eraseDups.filterMap (fun name => match name with
    | .free _ ty => if Order.listTy ty then some (.var name : Term) else none
    | _ => none)
  refs.reverse.take 2 |>.reverse

inductive Samples where
  | one (a : Term)
  | two (a b : Term) (cap : Int)

def capacity (a : Term) : Term → Option Int
  | .bin .eq (.len t) (.int k) => if t = a then some k else none
  | _ => none

def shape (g : Obligation) : Option Samples := do
  match lists g with
  | [a] => return .one a
  | [a,b] => return .two a b (← g.hyps.findSome? (capacity a))
  | _ => none

def count : Samples → Nat
  | .one _ => 3
  | .two .. => 6

def sample (x : Term) (n : Nat) : Samples → List Term
  | .one a => extraOne a x n
  | .two a b k => extra a b x k n

def extend (g : Obligation) (s : Samples) (x : Term) : Obligation :=
  let n := fresh g
  {g with binders := g.binders ++ (List.range (count s)).map (fun i => ⟨n+i,.MathInt,.result⟩)
          hyps := g.hyps ++ sample x n s}

def applyTo (g : Obligation) : Option Obligation := do
  let .bin .and (.bin .le (.int 0) x) (.bin .le y (.int hi)) := g.claim | none
  guard (x == y && hi == 18446744073709551615)
  let s ← shape g
  let n := fresh g
  guard (g.claim.low n && g.hyps.all (Term.low n))
  return extend g s x

variable [Meaning] {p : Schema.Program} {g h : Obligation} {s : Samples} {x : Term}

theorem lifted (n : Nat) (lt : ∀ v ∈ g.binders, v.id < n)
    (hyp : g.hyps.all (Term.low n) = true) (claim : g.claim.low n = true)
    (eq : fresh g = n) (proved : (extend g s x).Valid p) : g.Valid p := by
  intro ρ bound facts
  have same : Agree n ρ (extendEnv n ρ) := agrees
  refine (Term.sameHolds claim same).mpr (proved (extendEnv n ρ) ?_ ?_)
  · intro v mem
    simp only [extend,eq,List.mem_append] at mem
    rcases mem with old | new
    · rw [show extendEnv n ρ v.name = ρ v.name from (same.1 _ _ (lt v old)).symm]
      exact bound _ old
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp new
    change Fit p false .MathInt (extendEnv n ρ (.free (n+i) .MathInt))
    rw [show extendEnv n ρ (.free (n+i) .MathInt) = .int 0 from auxiliary (p := p) (Nat.le_add_right _ _)]
    exact .math
  intro t mem
  simp only [extend,eq,List.mem_append] at mem
  rcases mem with old | new
  · exact (Term.sameHolds (List.all_eq_true.mp hyp _ old) same).mp (facts t old)
  cases s with
  | one a => exact single t new
  | two a b k => exact extensions t new

theorem sufficient (made : applyTo g = some h) (proved : h.Valid p) : g.Valid p := by
  unfold applyTo at made
  split at made <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at made
  obtain ⟨_,_,made⟩ := made
  simp only [Bool.and_eq_true,Option.pure_def,Option.some.injEq] at made
  obtain ⟨s,_,_,⟨claim,hyps⟩,rfl⟩ := made
  exact lifted (fresh g) (Expansion.freshIndex g.binders 0).2 hyps claim rfl proved

end Receipts.Reads

#print axioms Receipts.Reads.lifted
#print axioms Receipts.Reads.sufficient
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
