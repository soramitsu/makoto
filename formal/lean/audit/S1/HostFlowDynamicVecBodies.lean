import HostFlowDynamicVecGoals

/-! A body row always contains the local check of every call.
    Only the two checked vector intrinsics are admitted. No user function,
    ghost argument or callee precondition can disappear at a call site. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.VecAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.StaticVec
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def target (p : Schema.Program) (f : Func) (i : Nat) := p.fns[i]?.any fun g =>
  g.requires.isEmpty && g.effects.all (fun e => f.effects.contains e) && g.body.isNone &&
  match g.intrinsic with
  | some (.Heap .VecNew) | some (.Heap .VecTryReserve) => true
  | _ => false

def instruction (p : Schema.Program) (f : Func) : StmtKind → Bool
  | .Let _ (.Use (.Move _)) | .Drop ⟨_,[]⟩ | .Return _ => true
  | .Call _ (.Fn i) _ [] => target p f i
  | _ => false

def supported (p : Schema.Program) (f : Func) (code : Block) :=
  f.contractCases.isEmpty && f.traitContract.isNone && f.intrinsic.isNone &&
  f.decreases.isEmpty && f.params.all (fun a => decide (a.mode ≠ .Ghost)) &&
  f.locals.all (fun d => !d.ghost) && code.all fun s => instruction p f s.kind

def vector (f : Func) : Bool := match f.ret with
  | .Vec _ => true
  | _ => false

def acceptedBody (p : Schema.Program) (f : Func) (code : Block) : Bool :=
  supported p f code && Calls.declared p f &&
    if vector f then Elements.scan p f (Static.begin f) none code
    else Line.scan p f (Static.begin f) none code

def bodyQuestions (p : Schema.Program) (f : Func) :=
  if vector f then questions p f else HeapAudit.questions p f

def inspect (p : Schema.Program) (item : Func × Nat) : Option (Nat × List Obligation) := do
  let f := item.1
  let code ← f.body
  guard (acceptedBody p f code)
  let gs ← bodyQuestions p f
  return (item.2,gs)

variable {p : Schema.Program} {f : Func} {i j : Nat} {code : Block}
    {rows : List (Nat × List Obligation)}

theorem checkedBody (table : (bodies p).mapM (inspect p) = some rows)
    (slot : p.fns[i]? = some f) (fn : f.body = some code) :
    acceptedBody p f code = true ∧
    ∃ gs, (i,gs) ∈ rows ∧ (if vector f then questions p f else HeapAudit.questions p f) = some gs := by
  have inside : (f,i) ∈ bodies p :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,by simp [fn]⟩
  obtain ⟨k,atSlot⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨r,found,test⟩ := (Discharged.indexed table).indexed k _ atSlot
  have here := List.mem_iff_getElem?.mpr ⟨k,found⟩
  simp only [inspect,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at test
  obtain ⟨_,good,_,ok,rfl⟩ := test
  exact ⟨good,_,here,ok⟩

theorem called (table : (bodies p).mapM (inspect p) = some rows)
    (slot : p.fns[i]? = some f) (fn : f.body = some code) {dst : Option Nat}
    {args : List Schema.Arg} {ghosts : List Spec} {site : Nat} {sp : Schema.Span}
    (call : Stmt.mk (.Call dst (.Fn j) args ghosts) site sp ∈ code) :
    ghosts = [] ∧ ∃ g, p.fns[j]? = some g ∧ g.requires = [] ∧ g.body = none ∧
      (g.intrinsic = some (.Heap .VecNew) ∨ g.intrinsic = some (.Heap .VecTryReserve)) := by
  have ready := (checkedBody table slot fn).1
  simp only [acceptedBody,Bool.and_eq_true] at ready
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready.1.1).2 _ call
  cases ghosts with
  | cons => contradiction
  | nil =>
    change target p f j = true at valid
    simp only [target,Option.any_eq_true,Bool.and_eq_true,List.isEmpty_iff,
      Option.isNone_iff_eq_none] at valid
    obtain ⟨g,idx,⟨⟨empty,_⟩,none⟩,ok⟩ := valid
    refine ⟨rfl,g,idx,empty,none,?_⟩
    split at ok <;> first | left; assumption | right; assumption | contradiction

theorem covers [Meaning] (table : (bodies p).mapM (inspect p) = some rows)
    (valid : ∀ r ∈ rows, ∀ g ∈ r.2, g.Valid p) : Elements.Table p := by
  intro i f code slot fn args typed req
  obtain ⟨checked,gs,here,test⟩ := checkedBody table slot fn
  simp only [acceptedBody,Bool.and_eq_true] at checked
  refine ⟨checked.1.2,?_⟩
  by_cases isVec : vector f = true
  · rw [if_pos isVec] at test
    exact .inl ⟨by simpa only [if_pos isVec] using checked.2,
      fun _ _ out => entails test (valid _ here) typed req out _⟩
  rw [if_neg isVec] at test
  exact .inr ⟨by simpa only [if_neg isVec] using checked.2,
    fun m _ out _ => HeapAudit.entails test (valid _ here) typed req out m.live.store⟩

#print axioms checkedBody
#print axioms called
#print axioms covers
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.VecAudit
