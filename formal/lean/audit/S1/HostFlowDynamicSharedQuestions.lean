import HostFlowDynamicSharedBranches

/-! Emit two obligations per postcondition in declaration order. The
    preconditions and payload shape facts are the only hypotheses.
    Neither the grant nor the denial depends on the other proof. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.Shared
open Raw.Full.SharedHeap (Interface Cell)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def goal (f : Func) (hyps : List Term) (claim : Term) : Obligation :=
  ⟨none,.postcondition,HeapAudit.initial f,hyps,claim⟩

def obligations (f : Func) (hs : List Term) (pair : Pair) :=
  [goal f hs pair.granted,goal f hs pair.denied]

def questions (p : Schema.Program) (a : Interface) (f : Func)
    (u : Export.Pending) : Option (List Obligation) := do
  guard (f.params.all (fun q => decide (q.mode ≠ .RefMut)))
  guard (f.requires.all fun c => total p f (HeapAudit.before f) c.prop)
  let ws ← shapes p (HeapAudit.initial f)
  let hs ← HeapAudit.formulas p (HeapAudit.before f) f.requires
  let t ← (HeapAudit.entryTerms f)[u.src]?
  let x ← t
  let pairs ← f.ensures.mapM fun c => branches p a f x c.prop
  let gs := pairs.flatMap (obligations f (ws ++ hs))
  guard (gs.all (·.closed p))
  return gs

variable {p : Schema.Program} {a : Interface} {f : Func} {args : List Full.Value}
    {u : Export.Pending} {o : Heap.Oracle} {base : Nat} {c : Option Cell}
    {gs : List Obligation}

theorem twice (f : Func) (hs : List Term) (pairs : List Pair) :
    (pairs.flatMap (obligations f hs)).length = 2 * pairs.length := by
  induction pairs with
  | nil => simp
  | cons z tail ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [obligations]
    omega

theorem size (ok : questions p a f u = some gs) :
    gs.length = 2 * f.ensures.length := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pairs,all,_,_,rfl⟩ := ok
  rw [twice,(Discharged.indexed all).size]

theorem source [Meaning] (ok : questions p a f u = some gs) (good : ∀ g ∈ gs, g.Valid p)
    (typed : Static.Admissible p f args) (req : Requires p f args)
    (receipt : Export.Issued p a o args base u c) (s : Store) :
    Promises p f args s (visible c) := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,plain,_,_,ws,shaped,hs,assumed,_,here,x,rfl,pairs,all,_,_,rfl⟩ := ok
  obtain ⟨fits,facts⟩ := typedInputs typed req shaped assumed
  have untouched : ∀ q ∈ f.params, q.mode ≠ .RefMut := by simpa using plain
  unfold Promises Goal.Post
  rw [finalsPlain untouched]
  intro clause mem
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨pair,index,read⟩ := (Discharged.indexed all).indexed i clause slot
  have yes := good (goal f (ws ++ hs) pair.granted)
    (List.mem_flatMap.mpr ⟨pair,List.mem_of_getElem? index,List.mem_cons_self⟩)
    (valuation f args) fits facts
  have no := good (goal f (ws ++ hs) pair.denied)
    (List.mem_flatMap.mpr ⟨pair,List.mem_of_getElem? index,by simp [obligations]⟩)
    (valuation f args) fits facts
  apply original (c := c) read yes no
  intro cell eq
  obtain ⟨arg,slot,_,_,selected,_⟩ := receipt
  subst c
  split at selected <;> try contradiction
  rw [show cell.value = arg from Option.some.inj selected]
  exact payload here slot

#print axioms size
#print axioms source
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.SharedAudit
