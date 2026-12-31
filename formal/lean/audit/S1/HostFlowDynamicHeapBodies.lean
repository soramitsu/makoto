import HostFlowDynamicHeapQuestions

/-! Accept a complete table of acyclic calls, with no hidden preconditions
    at call sites. Measure every body independently from the same program.
    Each application of a user function must have a checked row of its own. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open HostReserve.StaticBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def target (p : Schema.Program) (f : Func) (i : Nat) := p.fns[i]?.any fun g =>
  g.requires.isEmpty && g.effects.all (fun e => f.effects.contains e) &&
  match g.intrinsic with
  | none => g.body.isSome
  | some (.Heap .BoxTryNew) => g.body.isNone
  | _ => false

def instruction (p : Schema.Program) (f : Func) : StmtKind → Bool
  | .Let _ (.Use _) | .Drop ⟨_,[]⟩ | .Return _ => true
  | .Call _ (.Fn i) _ [] => target p f i
  | _ => false

def supported (p : Schema.Program) (f : Func) (code : Block) :=
  f.contractCases.isEmpty && f.traitContract.isNone && f.intrinsic.isNone &&
  f.decreases.isEmpty && f.params.all (fun a => decide (a.mode ≠ .Ghost)) &&
  f.locals.all (fun d => !d.ghost) && code.all fun s => instruction p f s.kind

structure Body where
  id : Nat
  cost : Across.Bound
  goals : List Obligation

def inspect (p : Schema.Program) (depth : Nat) (item : Func × Nat) : Option Body := do
  let f := item.1
  let code ← f.body
  guard (supported p f code)
  let cost ← Across.measure p f depth
  let gs ← questions p f
  return ⟨item.2,cost,gs⟩

variable {p : Schema.Program} {f : Func} {depth i j : Nat} {code : Block}
    {rows : List Body}

theorem checkedBody (table : (bodies p).mapM (inspect p depth) = some rows)
    (slot : p.fns[i]? = some f) (fn : f.body = some code) :
    supported p f code = true ∧
    ∃ r ∈ rows, r.id = i ∧ Across.measure p f depth = some r.cost ∧
      questions p f = some r.goals := by
  have inside : (f,i) ∈ bodies p :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,by simp [fn]⟩
  obtain ⟨k,atSlot⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨r,found,test⟩ := (Discharged.indexed table).indexed k _ atSlot
  have here := List.mem_iff_getElem?.mpr ⟨k,found⟩
  simp only [inspect,fn,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq] at test
  obtain ⟨_,good,_,cost,_,ok,rfl⟩ := test
  exact ⟨good,_,here,rfl,cost,ok⟩

theorem called (table : (bodies p).mapM (inspect p depth) = some rows)
    (slot : p.fns[i]? = some f) (fn : f.body = some code) {dst : Option Nat}
    {args : List Schema.Arg} {ghosts : List Spec} {site : Nat} {sp : Schema.Span}
    (call : Stmt.mk (.Call dst (.Fn j) args ghosts) site sp ∈ code) :
    ghosts = [] ∧ ∃ g, p.fns[j]? = some g ∧ g.requires = [] ∧
      ((g.intrinsic = some (.Heap .BoxTryNew) ∧ g.body = none) ∨
        (g.intrinsic = none ∧ ∃ r ∈ rows, r.id = j ∧
          Across.measure p g depth = some r.cost ∧ questions p g = some r.goals)) := by
  have ready := (checkedBody table slot fn).1
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 _ call
  cases ghosts with
  | cons => contradiction
  | nil =>
    change target p f j = true at valid
    simp only [target,Option.any_eq_true,Bool.and_eq_true,List.isEmpty_iff] at valid
    obtain ⟨g,idx,⟨empty,_⟩,ok⟩ := valid
    refine ⟨rfl,g,idx,empty,?_⟩
    split at ok <;> try contradiction
    · rename_i plain
      obtain ⟨_,body⟩ := Option.isSome_iff_exists.mp ok
      exact .inr ⟨plain,(checkedBody table idx body).2⟩
    exact .inl ⟨by assumption,Option.isNone_iff_eq_none.mp ok⟩

theorem covers [Meaning] (table : (bodies p).mapM (inspect p depth) = some rows)
    (valid : ∀ r ∈ rows, ∀ g ∈ r.goals, g.Valid p) : Across.Table p := by
  intro i f code slot fn
  obtain ⟨_,r,here,_,cost,test⟩ := checkedBody table slot fn
  refine ⟨depth,r.cost,cost,?_⟩
  intro args typed req
  exact .inl fun m _ out _ => entails test (valid _ here) typed req out m.live.store

#print axioms checkedBody
#print axioms called
#print axioms covers
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.HeapAudit
