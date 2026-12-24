import HeapProof
import Allocations
import Schema

/-! A direct heap call in the control semantics. The caller need not know
the allocation oracle or its cursor. The predicate interpreter binds
the entry snapshot before any returned roots are installed. -/
namespace Makoto.S1.Heap.Contracts
open Schema Windows

variable {α σ V : Type} {op : Call α} {t : Ty} {s : String} {f : Func}

def Obligation (f : Func) (op : Call α) (Q : Reply α → Prop) :=
  Requires f op ∧ ∀ r, Ensures f op r → Q r

theorem obligation_iff (h : record t s (tag op) = some f) (Q : Reply α → Prop) :
    Obligation f op Q ↔ rules2Wp op Q := by
  unfold Obligation rules2Wp wp
  rw [requires_iff h, available h]
  simp only [true_and]
  exact and_congr_right fun pre => forall_congr' fun _ => imp_congr_left (ensures_iff h pre)

/-- Applying a Core contract, forgetting the cursor and continuing with
the writeback is exactly the heap action rule in arbitrary control code. -/
theorem control {p : Makoto.S1.Program (Allocations.State σ) V}
    {caller : Nat × Allocations.State σ} {id : Fault}
    {read : σ → Call α} {write : σ → Reply α → σ}
    {Q : Makoto.S1.Post (Allocations.State σ) V} {state : Allocations.State σ}
    (h : record t s (tag (read state.frame)) = some f) :
    Makoto.S1.wp p caller (.act (Allocations.op id read write)) Q state ↔
    Obligation f (read state.frame) (fun r => ∀ n, Q (Allocations.store state write r n) .next) :=
  Allocations.wp_iff.trans (obligation_iff h _).symm

/-- The call always has a step. Its concrete reply satisfies the Core
postconditions and the continuation. Both the successful and failed
allocation paths respect the supplied whole-root frame. -/
theorem step {Q : Reply α → Prop} (h : record t s (tag op) = some f)
    (proof : Obligation f op Q) (o : Oracle) (k : Nat) (frame : Frame α)
    {ds : List Nat} (sep : ds.Nodup) (input : ds.map frame = inputs op) :
    ∃ r n, run o k op = some (r,n) ∧ n = k + draws op ∧
      Ensures f op r ∧ Q r ∧ ds.map (restore frame ds (writes r)) = writes r ∧
      ∀ i, i ∉ ds → restore frame ds (writes r) i = frame i := by
  have rule := ((obligation_iff h Q).mp proof).2
  obtain ⟨r,n,ok,count,post,rest⟩ := framed rule o k frame sep input
  exact ⟨r,n,ok,count,(ensures_iff h rule.1).mpr post,rest⟩

/-- A byte fixture consists of one direct call and a return per wrapper.
All arguments are forwarded in order. Moves and copies are distinguished
at the return. The Core validator supplies the typing of the wrapper. -/
private def passed (a : Arg) (p : Param) : Bool :=
  match a, p.mode with
  | .Value (.Copy i), .Value | .Mut ⟨i,[]⟩, .RefMut | .Shared ⟨i,[]⟩, .Ref =>
      i == p.localId
  | _, _ => false

private def returned (f : Func) (dst : Option Nat) (out : Option Operand) : Bool :=
  match f.ret, dst, out with
  | .Unit, none, none => true
  | .Int _, some i, some (.Copy j) | .Bool, some i, some (.Copy j)
  | .Vec _, some i, some (.Move j) | .Option _, some i, some (.Move j)
  | .Shared _, some i, some (.Move j) => i == f.params.length && i == j
  | _, _, _ => false

def direct (p : Schema.Program) (i : Nat) : Option (Func × Func) := do
  let wrapper ← p.fns[i]?
  let some [⟨.Call dst (.Fn target) actual [],0,_⟩, ⟨.Return out,1,_⟩] := wrapper.body | none
  let f ← p.fns[target]?
  guard (actual.length == f.params.length && (actual.zip f.params).all (fun (a,b) => passed a b))
  guard (wrapper.params.length == f.params.length &&
    (wrapper.params.zip f.params).all (fun (a,b) => a.localId == b.localId && a.mode == b.mode))
  guard (returned f dst out && !wrapper.isPublic && !wrapper.test && !wrapper.mayDiverge &&
    wrapper.intrinsic.isNone && wrapper.ensures.isEmpty && wrapper.decreases.isEmpty &&
    wrapper.traitContract.isNone && wrapper.contractCases.isEmpty && wrapper.effects == f.effects)
  return (wrapper,f)

structure Site where
  callee : Func
  assumed : ∀ (α : Type), Context α → Prop

def site (wrapper callee : Func) : Site :=
  ⟨callee, fun _ c => clauses c wrapper.requires⟩

def observed (p : Schema.Program) (i : Nat) : Option Site :=
  (direct p i).map (fun pair => site pair.1 pair.2)

def expected (t : Ty) (s : String) (k : HeapOp) : Option Site :=
  (record t s k).map (fun f => site f f)

/-- This comparison checks more than the intrinsic's name. It includes
its entire typed record and the meaning of the wrapper's own requires,
which have distinct source spans and inline origin. -/
def Linked (p : Schema.Program) (t : Ty) (s : String) :=
  ∀ {α : Type} (op : Call α), declared op = true →
    ∃ i, observed p i = expected t s (tag op)

theorem linked {p : Schema.Program} (checked : Linked p t s) (yes : declared op = true) :
    ∃ i g f, direct p i = some (g,f) ∧ record t s (tag op) = some f ∧
      (Requires g op ↔ Pre op) ∧ (∀ r, Pre op → (Ensures f op r ↔ Post op r)) := by
  obtain ⟨i,eq⟩ := checked op yes
  obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp ((coverage op t s).trans yes)
  unfold observed expected at eq
  rw [h,Option.map_some] at eq
  obtain ⟨⟨g,k⟩,seen,same⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl, clausesEq⟩ := Site.mk.inj same
  refine ⟨i,g,_,seen,h,?_,fun _ pre => ensures_iff h pre⟩
  rw [← requires_iff h]
  exact and_congr_right fun _ => (congrFun (congrFun clausesEq α) (entry op)).to_iff

theorem source {raw : CoreBytes.Bytes} {p : Schema.Program}
    (seen : CoreBytes.Projected raw Schema.decode p) (checked : Linked p t s)
    (yes : declared op = true) (o : Oracle) (k : Nat) :
    ∀ q, CoreBytes.Projected raw Schema.decode q →
      ∃ i g f, direct q i = some (g,f) ∧ record t s (tag op) = some f ∧
        (Requires g op ↔ Pre op) ∧
        (Requires g op → ∃ r n, run o k op = some (r,n) ∧ n = k + draws op ∧
          Ensures f op r ∧ Post op r) := by
  intro q h
  cases h.unique seen
  obtain ⟨i,g,f,directly,recEq,req,_⟩ := linked checked yes
  refine ⟨i,g,f,directly,recEq,req,?_⟩
  intro valid
  have pre := req.mp valid
  obtain ⟨r,n,step,post,advance⟩ := run_spec pre o k
  exact ⟨r,n,step,advance,(ensures_iff recEq pre).mpr post,post⟩

end Makoto.S1.Heap.Contracts
