import HostFlowDynamicSharedInputs

/-! Read both original result arms. With a grant the payload binder
    denotes the input selected by the allocation scan. A denial binds
    nothing. Refuse formulas with additional definedness obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Pair where
  granted : Term
  denied : Term

def total (p : Schema.Program) (f : Func) (env : Env) (s : Spec) : Bool :=
  (defined p env ⟨f.params.length,[],[]⟩ s).any List.isEmpty

def branches (p : Schema.Program) (a : Interface) (f : Func) (x : Term) :
    Spec → Option Pair
  | ⟨.Match ⟨.Result,ty,_⟩
      [⟨.Some (some b),yes⟩,⟨.None,no⟩],.Bool,_⟩ => do
    guard (ty = .Option (.Shared a.ty) ∧ b.ty = .Shared a.ty ∧ b.range.isNone ∧
      yes.ty = .Bool ∧ no.ty = .Bool)
    let env := HeapAudit.before f
    guard (total p f (env.bind b.id x) yes && total p f env no)
    let t ← render p (env.bind b.id x) true yes
    let u ← render p env true no
    return ⟨t,u⟩
  | _ => none

variable {p : Schema.Program} {a : Interface} {f : Func} {args : List Full.Value}
    {spec : Spec} {x : Term} {pair : Pair} {c : Option Cell}

theorem original [Meaning] (ok : branches p a f x spec = some pair)
    (yes : pair.granted.holds p (valuation f args))
    (no : pair.denied.holds p (valuation f args))
    (fit : ∀ cell, c = some cell → x.val p (valuation f args) = image cell.value) :
    (mean p (observation args (visible c)) spec).yes := by
  unfold branches at ok
  split at ok <;> try contradiction
  rename_i ty sp b grant deny loc
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,⟨rfl,_⟩,_,_,t,left,u,right,rfl⟩ := ok
  have aligned := inputs (p := p) (args := args) (f := f) (visible c)
  cases c with
  | some cell =>
    have view := aligned.bind (a := x) b.id
    rw [fit cell rfl] at view
    have same := renders grant view left
    simp only [Right,ite_true] at same
    simpa [mean,meanArms,Goal.final,either,Matches,tagged,observation,visible,image,Goal.label,
      Goal.View.names,variantOf,Goal.View.parts,Goal.inside,chosen] using same.mp yes
  | none =>
    have same := renders deny aligned right
    simp only [Right,ite_true] at same
    simpa [mean,meanArms,Goal.final,either,Matches,tagged,observation,visible,image,Goal.label,
      Goal.View.names,variantOf,Goal.View.parts] using same.mp no

#print axioms original
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
