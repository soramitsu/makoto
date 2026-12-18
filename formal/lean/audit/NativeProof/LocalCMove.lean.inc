import LocalCExtension
import LocalCLibrary

/-!
The copy wrapper in transfer_observe.c, after evaluation of its arguments.
The two observers run on the actual live map before and after the primitive.
Their scratch writes may change private bytes and their output may change
private streams. Only the move itself is allowed to change the visible range.
-/
namespace NativeProof.LocalCMove
open LocalCFrame (Memory Visible Agree Action Effect permit evaluate install window plan)
open LocalCEvaluation (Tree Policy Files Eval Inserts Ready matchesFiles chain)

def Readable (m : Memory) (p n : Nat) : Prop :=
  ∀ i, i < n → ∃ b, m (p+i) = .byte b

def Writable (m : Memory) (p n : Nat) : Prop :=
  ∀ i, i < n → m (p+i) ≠ .freed

def Public (v : Visible) (p n : Nat) : Prop :=
  ∀ i, i < n → v (p+i) = true

-- A range ending at the one-past pointer is permitted. A zero-length
-- range takes no byte from either operand. Both arguments are non-null.
structure Valid (v : Visible) (m : Memory) (d s n : Nat) (overlap : Bool) : Prop where
  source : Public v s n
  target : Public v d n
  input : Readable m s n
  output : Writable m d n
  separate : overlap = false → d+n ≤ s ∨ s+n ≤ d
  src : s ≠ 0
  dst : d ≠ 0
  srcEnd : s+n < 2^64
  dstEnd : d+n < 2^64
  width : n ≤ 48*8

abbrev Observer := Nat → Nat → Tree Unit

def original (d s n : Nat) (overlap : Bool) : Tree Effect :=
  .access (.move d s n overlap) .done

-- Keep the primitive's return value across the destination observation.
-- Only the selected memcpy or memmove executes, and only once.
def instrumented (before after : Observer) (d s n : Nat) (overlap : Bool) : Tree Effect :=
  chain (fun _ => .access (.move d s n overlap) (fun result =>
    chain (fun _ => .done result) (after d n))) (before s n)

def effect (m : Memory) (d s n : Nat) (overlap : Bool) :=
  plan (.move d s n overlap) (window m ⟨s,n⟩)

variable {v : Visible} {m t : Memory} {f g : Files} {p : Policy}
    {before after : Observer} {d s n : Nat} {overlap : Bool}

private theorem allowed (src : Public v s n) (dst : Public v d n) :
    permit v .program (.move d s n overlap) = true := by
  simp only [permit, Bool.and_eq_true, LocalCFrame.source, LocalCFrame.target,
    LocalCFrame.covered_iff, LocalCFrame.inside]
  constructor
  · intro i hi
    simpa only [Nat.add_sub_of_le hi.1] using src (i-s) (by omega)
  · intro i hi
    simpa only [Nat.add_sub_of_le hi.1] using dst (i-d) (by omega)

theorem primitive (valid : Valid v m d s n overlap) :
    evaluate m (.move d s n overlap) = some (effect m d s n overlap) := by
  have legal : LocalCFrame.legal (.move d s n overlap) = true := by
    cases overlap
    · have h := valid.separate rfl
      simp [LocalCFrame.legal, LocalCFrame.source, LocalCFrame.target, LocalCFrame.apart, h]
    · rfl
  have src : (window m ⟨s,n⟩).all LocalCFrame.initialized = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i, bound, rfl⟩ := List.mem_map.mp hc
    obtain ⟨b, hb⟩ := valid.input i (List.mem_range.mp bound)
    simp [hb, LocalCFrame.initialized]
  have dst : (window m ⟨d,n⟩).all (LocalCFrame.writable (.move d s n overlap)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i, bound, rfl⟩ := List.mem_map.mp hc
    simp [LocalCFrame.writable, valid.output i (List.mem_range.mp bound)]
  have size : (window m ⟨s,n⟩).length = n := by simp [window]
  simp [evaluate, legal, LocalCFrame.source, LocalCFrame.target, src, dst, plan, size, effect]

-- Composing with a private computation. A subsequent expression can
-- depend on visible memory but must tolerate the observer's private state.
theorem continueReady {α : Type} {obs : Tree Unit} {k : Unit → Tree α}
    (added : Inserts v (.done ()) obs) (start : Ready p obs m f)
    (finish : ∀ u h, Agree v m u → Ready p (k ()) u h) :
    Ready p (chain k obs) m f := by
  induction obs generalizing m f with
  | done x =>
    cases x
    exact finish m f (fun _ _ => rfl)
  | stop => simp [Ready] at start
  | access | send | forward => cases added
  | probe a l ih =>
    cases added with
    | probe ok next =>
      rw [Ready] at start
      obtain ⟨e, got, rest⟩ := start
      rw [chain, Ready]
      refine ⟨e, got, ih _ (next e) rest ?_⟩
      intro u h eq
      exact finish u h (fun i hi => (LocalCFrame.probe_step ok m e i hi).trans (eq i hi))
  | log d c rc copy late l ih =>
    cases added with
    | log _ next =>
      rw [Ready] at start
      obtain ⟨out, ans, hook, got, rest⟩ := start
      rw [chain, Ready]
      exact ⟨out, ans, hook, got, ih _ (next ans) rest finish⟩

theorem inserts (src : Public v s n) (dst : Public v d n)
    (pre : Inserts v (.done ()) (before s n))
    (post : Inserts v (.done ()) (after d n)) :
    Inserts v (original d s n overlap) (instrumented before after d s n overlap) := by
  apply LocalCEvaluation.sequence (k := fun _ => original d s n overlap) pre
  intro _
  apply Inserts.access (allowed src dst)
  intro e
  exact LocalCEvaluation.sequence (k := fun _ => .done e) (l := fun _ => .done e)
    post (fun _ => .done)

theorem ready (src : Public v s n) (dst : Public v d n)
    (pre : Inserts v (.done ()) (before s n))
    (post : Inserts v (.done ()) (after d n))
    (start : Ready p (before s n) m f)
    (finish : ∀ u h, Readable u d n → Ready p (after d n) u h) :
    Ready p (instrumented before after d s n overlap) m f := by
  apply continueReady pre start
  intro u h eq
  rw [Ready]
  intro e got
  have safe : Readable (install u (.move d s n overlap) e) d n := by
    intro i hi
    obtain ⟨b, _, hb⟩ := (LocalCFrame.snapshot got).2 i hi
    exact ⟨b, hb⟩
  exact continueReady (k := fun _ => .done e) post (finish _ h safe) (fun _ _ _ => True.intro)

-- The source precondition can be transported from the original memory.
-- No successful raw run, move result or destination bytes are inputs.
theorem execute (valid : Valid v m d s n overlap)
    (mem : Agree v m t) (io : matchesFiles f g)
    (pre : Inserts v (.done ()) (before s n))
    (post : Inserts v (.done ()) (after d n))
    (start : Readable t s n → Ready p (before s n) t g)
    (finish : ∀ u h, Readable u d n → Ready p (after d n) u h) :
    let e := effect m d s n overlap
    let a := Action.move d s n overlap
    let final := install m a e
    e.result = .address d ∧
    Eval p (original d s n overlap) m f e final f [.access a e] ∧
    ∃ u h, Eval p (instrumented before after d s n overlap) t g e u h [.access a e] ∧
      Agree v final u ∧ matchesFiles f h := by
  have readable : Readable t s n := by
    intro i hi
    rw [← mem (s+i) (valid.source i hi)]
    exact valid.input i hi
  have step := primitive valid
  have raw := Eval.access (p := p) (k := Tree.done) (f := f) step Eval.done
  exact ⟨(LocalCFrame.snapshot step).1, raw,
    LocalCEvaluation.extendsRun (inserts valid.source valid.target pre post) mem io
      (ready valid.source valid.target pre post (start readable) finish) raw⟩

run_cmd do
  checkNativeProofAxioms ``primitive
  checkNativeProofAxioms ``continueReady
  checkNativeProofAxioms ``inserts
  checkNativeProofAxioms ``ready
  checkNativeProofAxioms ``execute

end NativeProof.LocalCMove
