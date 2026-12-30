import HostHeapConsumeCheck
import HostFlowDynamicSharedSource

/-! A consuming call moves all inputs, receives the Shared option,
    and retires each alias on the grant path. Read both real headers
    and the callee's allocation scan without deleting any contracts. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Consume (Job)
open Raw.Full.SharedHeap (typedAt)

def caller (p : Schema.Program) (a : Interface) (f : Func) : Option Job := do
  guard (f.intrinsic.isNone && f.traitContract.isNone && f.contractCases.isEmpty &&
    f.decreases.isEmpty && !f.mayDiverge)
  guard (f.ret = .Unit ∧ f.effects.contains .Alloc = true)
  guard (slotKinds f.params.length f.locals ∧ f.params.length ≤ f.locals.length)
  guard (f.params.zipIdx.all fun (q,i) =>
    q.localId == i && decide (q.mode = ParamMode.Value) && typedAt f i a.ty)
  let r ← f.body.bind Consume.extract
  guard (Consume.forwarded f r.args ∧ typedAt f r.dst (.Option (.Shared a.ty)) ∧
    typedAt f r.root (.Shared a.ty) ∧ r.root ≠ r.dst)
  guard (Alias.scan p f a [r.root] r.arm)
  let g ← p.fns[r.callee]?
  guard (g.params.length = f.params.length ∧ g.effects.all (fun e => f.effects.contains e) = true)
  guard (SharedAudit.policy p g a)
  let code ← g.body
  let (u,n) ← Export.scan p g a (Export.start g) code
  return ⟨r,g,code,u,n⟩

variable {p : Schema.Program} {a : Interface} {f : Func} {j : Job}

theorem checked (ok : caller p a f = some j) : Consume.Checked p a f j := by
  simp only [caller,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,List.all_eq_true,Prod.exists] at ok
  obtain ⟨_,_,_,⟨ret,_⟩,_,⟨kinds,size⟩,_,all,r,⟨code,fn,ex⟩,_,⟨moves,opt,bind,neq⟩,
    _,arm,g,idx,_,⟨same,_⟩,_,policy,body,found,u,n,test,rfl⟩ := ok
  refine ⟨ret,kinds,size,List.all_eq_true.mpr ?_,?_,?_,moves,opt,bind,neq,arm,idx,same,
    found,SharedAudit.header policy,test⟩
  · intro qi mem
    simpa only [Bool.and_eq_true] using (Bool.and_eq_true_iff.mp (all qi mem)).1
  · intro i lt
    exact (Bool.and_eq_true_iff.mp (all (f.params[i],i)
      (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)))).2
  unfold Consume.extract at ex
  split at ex <;> try contradiction
  split at ex <;> try contradiction
  rename_i equal
  subst_vars
  cases ex
  exact fn

/-- Each obligation is at the actual call site. Forwarding is the
    identity on parameter indices, proved on the call's operands. -/
def demand (f : Func) (site : Nat) (hs : List Term) (claim : Term) : Obligation :=
  ⟨some site,.precondition,HeapAudit.initial f,hs,claim⟩

def demands (p : Schema.Program) (f : Func) (j : Job) : Option (List Obligation) := do
  let before := HeapAudit.before f
  guard (j.fn.requires.all fun c => SharedAudit.total p f before c.prop)
  let ws ← shapes p (HeapAudit.initial f)
  let hs ← HeapAudit.formulas p before f.requires
  let cs ← HeapAudit.formulas p before j.fn.requires
  let gs := cs.map (demand f j.caller.init.1 (ws ++ hs))
  guard (gs.all (·.closed p))
  return gs

theorem size {gs : List Obligation} (ok : demands p f j = some gs) :
    gs.length = j.fn.requires.length := by
  simp only [demands,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,terms,_,_,rfl⟩ := ok
  rw [List.length_map]
  exact (Discharged.indexed terms).size

/-- The callee precondition follows from the caller's hypotheses,
    including the type and slice bounds of the moved arguments. -/
theorem forwarded [Meaning] {gs : List Obligation} {args : List Full.Value}
    (call : Consume.Checked p a f j) (ok : demands p f j = some gs)
    (proved : ∀ g ∈ gs, g.Valid p)
    (typed : Static.Admissible p f args) (pre : Requires p f args) :
    Requires p j.fn args := by
  constructor
  · intro i v d ty slot decl slice
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    rw [typed.count] at lt
    obtain ⟨_,src,ini,srcTy⟩ := Export.atLocal (call.typed i lt)
    obtain ⟨_,other,found,tyEq⟩ := Export.atLocal (call.header.typed i (call.same.symm ▸ lt))
    cases Option.some.inj (decl.symm.trans found)
    exact pre.1 i v src ty slot ini (srcTy.trans (tyEq.symm.trans slice))
  simp only [demands,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,ws,shaped,hs,assumed,cs,terms,_,_,rfl⟩ := ok
  obtain ⟨fits,facts⟩ := SharedAudit.typedInputs typed pre shaped assumed
  intro c member
  obtain ⟨x,mem,rendered⟩ := (HeapAudit.eachFormula terms).1 c member
  have holds := proved _ (List.mem_map_of_mem (f := demand f j.caller.init.1 (ws ++ hs)) mem)
    (SharedAudit.valuation f args) fits facts
  have same := renders c.prop
    (SharedAudit.inputs (p := p) (f := f) (args := args) Full.unit) rendered
  simp only [Right,ite_true] at same
  simpa [SharedAudit.observation,Full.unit,image,Goal.label] using same.mp holds

#print axioms checked
#print axioms size
#print axioms forwarded
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.TransferAudit
