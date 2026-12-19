import ArrayGate
import MixedPaths

/-! End-to-end statement for the projected call grammar. Start with
arbitrary argument values satisfying the original entry facts. Both the
actual prefix and the callee execute before write-back. Returned slices
are read back exactly, even if the restore order changes. -/
namespace Makoto.S1.ArrayCall
open Windows Projection Loans

abbrev packed (ρ : Env) := (ρ.lists 0).map (Value.num .u8)

def Shape.saved (q : Shape) (call : Frame) := Mixed.caller call q.plan

def Shape.finalFrame (q : Shape) (call : Frame) (ys : List Value) :=
  setSlot (q.saved call) 0 (some (.array ys))

structure Trace (q : Shape) (ρ : Env) (s call entry out : Frame) (ys : List Value) : Prop where
  prefixRun : run 0 s q.steps = some call
  model : Models q (q.steps.foldl Step.run ρ) call q.finalCtx
  original : call 0 = some (.array (packed ρ))
  separation : Mixed.Paths.terms id q.plan.loans = some (pairTerms q.plan.loans)
  disjoint : pairs (q.saved call) q.plan.loans = true
  prepared : Mixed.prepare call q.plan = some (q.saved call,entry)
  bindings : Mixed.Bound call q.plan entry
  requires : ∀ i ∈ q.needs, ∃ vs, entry i = some (.array vs) ∧ 0 < vs.length
  helper : q.body entry = some out
  effect : q.Effect entry out
  size : ys.length = (packed ρ).length
  finish : Mixed.finish q.plan (q.saved call) out .unit = some (q.finalFrame call ys)
  readback : ∀ g ∈ q.plan.loans, Loans.read (q.finalFrame call ys) g =
    if g.exclusive then out g.formal else Loans.read (q.saved call) g
  untouched : ∀ k, (∀ g ∈ q.plan.loans, g.exclusive = true → ¬ Window.covers (q.saved call) g k) →
    ys[k]? = (packed ρ)[k]?
  frame : ∀ j, j ≠ 0 → q.finalFrame call ys j = q.saved call j
  consumed : ∀ i, q.plan.moved i = true → q.finalFrame call ys i = none
  perm : ∀ hs, q.plan.loans.Perm hs → restore out hs (q.saved call) = some (q.finalFrame call ys)

def Shape.Correct (q : Shape) :=
  ∀ ρ, Holds ρ q.start.facts → ∀ s, Models q ρ s q.start →
    ∃ call entry out ys, Trace q ρ s call entry out ys

variable {q : Shape} {s out : Frame} {bytes : CoreBytes.Bytes} {v : Inventory}

private theorem returned (results : ∀ g ∈ q.plan.loans, Window.Returned s out g) :
    Mixed.returned q.plan out = true := by
  apply List.all_eq_true.mpr
  intro g mem
  by_cases ex : g.exclusive = true
  · obtain ⟨v,slot,live,_⟩ := results g mem ex
    simp [readSlot,guard,slot,live]
  · simp [ex]

theorem Shape.execute (ready : q.Ready) (small : q.Bounded)
    (valid : Valid (q.goals q.plan.loans)) : q.Correct := by
  intro ρ facts s model
  obtain ⟨wire,body,order,paths,loans,values⟩ := ready
  obtain ⟨first,same,hs,pairRows,preRows⟩ := Shape.established order facts valid
  have steps := (valid_append.mp (valid_append.mp (valid_append.mp valid).1).1).2
  obtain ⟨call,prefixRun,last⟩ := executed order facts steps small.2.2.2.2 model
  have root : call 0 = some (.array (packed ρ)) := by
    rw [last.1,← same.1]
  have saved := (Shape.root_unchanged (s := call) wire).trans root
  have live : ∀ x ∈ packed ρ, x.allowed .read = true := by
    intro x mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have copyable : ∀ x ∈ packed ρ, x.allowed .copy = true := by
    intro x mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have linked : ∀ g ∈ q.plan.loans, Linked (q.steps.foldl Step.run ρ) (q.saved call) (packed ρ).length g :=
    fun g mem => uses_linked hs (saved_sizes last values) (by simp [packed,← same.1]) (List.all_eq_true.mp loans g mem)
  have checked := fun g mem => (linked g mem).valid
  have emitted := Mixed.Paths.array_terms linked paths pairRows
  have sep := ((Mixed.Paths.pairs_iff (Mixed.Paths.array_aligned linked)).mpr
    ⟨_,emitted,pairRows⟩).2
  obtain ⟨entry,start,bound⟩ := Shape.prepared wire
    (fun b mem => value_live last (List.all_eq_true.mp values b mem))
    sep (fun g mem => (checked g mem).ready saved live)
  have needs := needs_entry bound saved linked preRows
  obtain ⟨out,ran,effect,results⟩ :=
    Shape.body_ok wire body first bound checked saved live copyable needs
      (moved_boxes last values bound)
  obtain ⟨ys,done,len,every,free,frame⟩ := Window.restore_all saved checked sep results
  refine ⟨call,entry,out,ys,prefixRun,last,root,emitted,sep,start,bound,needs,ran,effect,
    len,?_,every,free,frame,?_,?_⟩
  · simp [Mixed.finish,guard,returned results,done,Mixed.result,wire.1,finalFrame,Shape.saved]
  · intro i moved
    have off : i ≠ 0 := by rintro rfl; simp [wire.2.2.1] at moved
    exact (frame i off).trans (if_pos moved)
  · exact fun _ perm => (Window.restore_perm saved checked sep results perm).symm.trans done

theorem Shape.initial_trace (correct : q.Correct) {ρ : Env} (facts : Holds ρ q.start.facts) :
    ∃ call entry out ys, Trace q ρ (q.initial ρ) call entry out ys :=
  correct ρ facts _ (q.initial_models ρ)

theorem released (source : CoreBytes.Projected bytes ArrayCall.read q)
    (seen : Matches q v) (valid : Valid v.rows) :
    ∀ t, CoreBytes.Projected bytes ArrayCall.read t → t.Correct := by
  intro t h
  cases source.unique h
  obtain ⟨ready,small,_⟩ := connected source
  exact Shape.execute ready small (seen.raw.symm ▸ valid)

end Makoto.S1.ArrayCall
