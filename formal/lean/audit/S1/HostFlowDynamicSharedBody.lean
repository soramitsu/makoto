import HostFlowDynamicSharedQuestions

/-! Keep the original function and its contracts. The control scan
    supplies the one label consumed by the goal generator. Every Call
    must be an actual SharedTryNew declaration with the canonical record,
    exactly one moved input and no ghost arguments. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Raw.Full.SharedHeap (linkedOp typedAt)

def policy (p : Schema.Program) (f : Func) (a : Interface) :=
  f.intrinsic.isNone && f.traitContract.isNone && f.contractCases.isEmpty &&
  f.decreases.isEmpty && f.effects.contains .Alloc && decide (f.ret = .Option (.Shared a.ty)) &&
  Static.bounded p 64 a.ty && slotKinds f.params.length f.locals &&
  decide (f.params.length ≤ f.locals.length) &&
  f.params.zipIdx.all fun (q,i) =>
    q.localId == i && decide (q.mode = ParamMode.Value) && typedAt f i a.ty

def inspect (p : Schema.Program) (a : Interface) (item : Func × Nat) :
    Option (Nat × List Obligation) := do
  let (f,i) := item
  guard (policy p f a)
  let code ← f.body
  let (u,_) ← Export.scan p f a (Export.start f) code
  let gs ← questions p a f u
  return (i,gs)

variable {p : Schema.Program} {a : Interface} {f : Func} {u : Export.Pending}
  {r : Export.Inventory} {code : Block} {count i : Nat} {rows : List (Nat × List Obligation)}

theorem header (ok : policy p f a = true) : Export.Header p f a := by
  simp only [policy,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,alloc⟩,ret⟩,bounded⟩,kinds⟩,length⟩,all⟩ := ok
  refine ⟨alloc,ret,bounded,kinds,length,List.all_eq_true.mpr ?_,?_⟩
  · intro qi mem
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using (all qi mem).1
  intro k lt
  exact (all (f.params[k],k) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt))).2

theorem selected (table : (bodies p).mapM (inspect p a) = some rows)
    (slot : p.fns[i]? = some f) (fn : f.body = some code) :
    Export.Header p f a ∧ ∃ u n gs, (i,gs) ∈ rows ∧
      Export.scan p f a (Export.start f) code = some (u,n) ∧ questions p a f u = some gs := by
  have inside : (f,i) ∈ bodies p :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,by simp [fn]⟩
  obtain ⟨k,atSlot⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨row,found,test⟩ := (Discharged.indexed table).indexed k _ atSlot
  simp only [inspect,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.exists] at test
  obtain ⟨_,good,x,n,cost,gs,ok,rfl⟩ := test
  exact ⟨header good,x,n,gs,List.mem_of_getElem? found,cost,ok⟩

theorem called {dst : Option Nat} {target : Callee} {args : List Schema.Arg}
    {ghosts : List Schema.Spec} {site : Nat} {loc : Schema.Span}
    (ok : Export.scan p f a r code = some (u,count))
    (atCall : Stmt.mk (.Call dst target args ghosts) site loc ∈ code) :
    ghosts = [] ∧ ∃ d j k g decl, dst = some d ∧ target = .Fn j ∧
      args = [.Value (.Move k)] ∧ p.fns[j]? = some g ∧ g.body = none ∧
      Heap.Contracts.record a.ty a.spelling .SharedTryNew = some decl ∧ g.json = decl.json := by
  induction code generalizing r with
  | nil => contradiction
  | cons stmt tail ih =>
    rw [Export.scan] at ok
    split at ok
    · rename_i last
      rw [List.isEmpty_iff.mp last] at atCall
      cases List.mem_singleton.mp atCall
      contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨next,test,more⟩ := ok
    rcases List.mem_cons.mp atCall with rfl|inside
    · change Export.transition p f a r (.Call dst target args ghosts) = some next at test
      unfold Export.transition at test
      split at test <;> try contradiction
      rename_i shape
      cases shape
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at test
      obtain ⟨g,idx,_,⟨tag,matched⟩,_⟩ := test
      obtain ⟨h,decl,found,record,eq⟩ := EchoShared.sameRecord matched
      rw [idx] at found
      cases found
      exact ⟨rfl,_,_,_,g,decl,rfl,rfl,rfl,idx,Calls.opBody tag,record,eq⟩
    exact ih more inside

#print axioms selected
#print axioms called
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
