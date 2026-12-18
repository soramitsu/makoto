import LocalCEvaluation

/-!
Which original runs extend to successful observed runs? The extra demand
is local to the instrumented side. A retained memory instruction imposes
no new success requirement. Only the continuation reached by that
instruction needs to support its probes. Extra accesses, file writes
and checks must succeed. No input from the original execution, e.g. a
branch outcome or the expected output trace, is supplied to Ready.
-/
namespace NativeProof.LocalCEvaluation
open LocalCFrame (Action Effect Visible Memory Agree permit evaluate install)
open LocalStdioForward (Answer checked)

variable {α β : Type}

def Ready (p : Policy) : Tree α → Memory → Files → Prop
  | .done _, _, _ => True
  | .stop, _, _ | .send .., _, _ => False
  | .access a k, m, f =>
    ∀ e, evaluate m a = some e → Ready p (k e) (install m a e) f
  | .probe a k, m, f =>
    ∃ e, evaluate m a = some e ∧ Ready p (k e) (install m a e) f
  | .forward d c rc copy late k, m, f =>
    ∃ s ans hook, checked p (f d) c rc copy late = .done s ans hook ∧
      Ready p (k ans) m (put f d s)
  | .log d c rc copy late k, m, f =>
    ∃ s ans hook, checked p (f d) c rc copy late = .done s ans hook ∧
      Ready p (k ans) m (put f d s)

theorem extendsRun {v : Visible} {r w : Tree α} {p : Policy} {m t u : Memory}
    {f g h : Files} {x : α} {es : List Event}
    (added : Inserts v r w) (mem : Agree v m t) (io : matchesFiles f g)
    (extra : Ready p w t g) (exec : Eval p r m f x u h es) :
    ∃ t' g', Eval p w t g x t' g' es ∧ Agree v u t' ∧ matchesFiles h g' := by
  induction added generalizing m t f g es with
  | done =>
    cases exec
    exact ⟨_, _, .done, mem, io⟩
  | stop => simp [Ready] at extra
  | access ok _ ih =>
    cases exec with
    | access got next =>
      obtain ⟨read, step⟩ := LocalCFrame.program_step mem ok
      rw [Ready] at extra
      have same := read.symm.trans got
      obtain ⟨_, _, run, endMem, endIO⟩ := ih _ (step _) io (extra _ same) next
      exact ⟨_, _, .access same run, endMem, endIO⟩
  | probe ok _ ih =>
    rw [Ready] at extra
    obtain ⟨e, got, more⟩ := extra
    have agree : Agree v m _ := fun i hi =>
      (mem i hi).trans (LocalCFrame.probe_step ok t e i hi)
    obtain ⟨_, _, run, endMem, endIO⟩ := ih _ agree io more exec
    exact ⟨_, _, .probe got run, endMem, endIO⟩
  | @forward d c rc copy late k l pub _ ih =>
    rw [Ready] at extra
    obtain ⟨s, ans, _, got, more⟩ := extra
    cases exec with
    | @send _ _ _ _ _ _ base _ _ _ _ _ wrote next =>
      have read := got
      rw [← io d pub] at read
      obtain ⟨s', _, _, plain, same, _⟩ := LocalStdioForward.forwarded read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (wrote.symm.trans plain))
      have files : matchesFiles (put f d base) (put g d s) := by
        intro i hi
        by_cases eq : i = d
        · simp [put, eq, same]
        · simp [put, eq, io i hi]
      obtain ⟨_, _, run, endMem, endIO⟩ := ih _ mem files more next
      exact ⟨_, _, .forward got run, endMem, endIO⟩
  | @log _ d _ _ _ _ _ priv _ ih =>
    rw [Ready] at extra
    obtain ⟨s, ans, _, got, more⟩ := extra
    have files : matchesFiles f (put g d s) := by
      intro i hi
      have ne : i ≠ d := by omega
      simp [put, ne, io i hi]
    obtain ⟨_, _, run, endMem, endIO⟩ := ih _ mem files more exec
    exact ⟨_, _, .log got run, endMem, endIO⟩

-- No stronger side condition than successful execution is hidden in Ready.
theorem necessary {v : Visible} {r w : Tree α} {p : Policy} {t u : Memory}
    {g h : Files} {x : α} {es : List Event} (added : Inserts v r w)
    (exec : Eval p w t g x u h es) : Ready p w t g := by
  induction added generalizing t g es with
  | done => exact True.intro
  | stop => cases exec
  | access _ _ ih =>
    cases exec with
    | access got next =>
      rw [Ready]
      intro e also
      cases Option.some.inj (also.symm.trans got)
      exact ih _ next
  | probe _ _ ih =>
    cases exec with
    | probe got next =>
      rw [Ready]
      exact ⟨_, got, ih _ next⟩
  | forward _ _ ih =>
    cases exec with
    | forward got next =>
      rw [Ready]
      exact ⟨_, _, _, got, ih _ next⟩
  | log _ _ ih =>
    cases exec with
    | log got next =>
      rw [Ready]
      exact ⟨_, _, _, got, ih _ next⟩

theorem criterion {v : Visible} {r w : Tree α} {p : Policy} {m t u : Memory}
    {f g h : Files} {x : α} {es : List Event}
    (added : Inserts v r w) (mem : Agree v m t) (io : matchesFiles f g)
    (exec : Eval p r m f x u h es) :
    Ready p w t g ↔ ∃ t' g', Eval p w t g x t' g' es ∧ Agree v u t' ∧ matchesFiles h g' := by
  constructor
  · exact fun ready => extendsRun added mem io ready exec
  · rintro ⟨_, _, run, _, _⟩
    exact necessary added run

-- The return value of the first expression selects the second. Follows
-- the taken side of a short circuit and never evaluates its skipped arm.
def chain (k : α → Tree β) : Tree α → Tree β
  | .done x => k x
  | .stop => .stop
  | .access a l => .access a (fun e => chain k (l e))
  | .probe a l => .probe a (fun e => chain k (l e))
  | .send d c rc l => .send d c rc (fun a => chain k (l a))
  | .forward d c rc copy late l => .forward d c rc copy late (fun a => chain k (l a))
  | .log d c rc copy late l => .log d c rc copy late (fun a => chain k (l a))

theorem sequence {v : Visible} {r w : Tree α} {k l : α → Tree β}
    (first : Inserts v r w) (rest : ∀ x, Inserts v (k x) (l x)) :
    Inserts v (chain k r) (chain l w) := by
  induction first with
  | done => simp only [chain]; apply rest
  | stop => rw [chain]; exact .stop
  | access ok _ ih => simp only [chain]; exact .access ok ih
  | probe ok _ ih => rw [chain]; exact .probe ok ih
  | forward pub _ ih => simp only [chain]; exact .forward pub ih
  | log priv _ ih => rw [chain]; exact .log priv ih

-- The source pointer can name any byte, even a byte read or modified by
-- the operand. The result of the operand is retained in both schedules.
theorem sample {v : Visible} {r w : Tree α} (inner : Inserts v r w)
    (p n : Nat) (after : α → Nat) :
    Inserts v r (.probe (.load p n) (fun _ => w)) ∧
    Inserts v (chain Tree.done r)
      (chain (fun x => .probe (.load (after x) n) (fun _ => .done x)) w) := by
  have read : ∀ addr, permit v .probe (.load addr n) = true := by
    intro addr
    rfl
  exact ⟨.probe (read _) (fun _ => inner),
    sequence inner (fun _ => .probe (read _) (fun _ => .done))⟩

run_cmd do
  checkNativeProofAxioms ``extendsRun
  checkNativeProofAxioms ``necessary
  checkNativeProofAxioms ``criterion
  checkNativeProofAxioms ``sequence
  checkNativeProofAxioms ``sample

end NativeProof.LocalCEvaluation
