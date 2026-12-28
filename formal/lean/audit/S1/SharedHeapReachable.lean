import SharedHeapDispatch
import TaskSelectionProgress
import TaskTermination

/-! Ownership along every running prefix, progress with the handle
    discipline and bounded completion for locally ranked dispatches. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule
open Tasks
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {Q V F : Type} [DecidableEq V] {view : View Q V}
    {m : Machine Q V F} {spec : Spec Q V} {root : Nat}
    {a b : Pool Q V} {s : SharedHeap.State} {q : Q}

def startPool (root : Nat) (q : Q) : Pool Q V :=
  ⟨Table.empty.push (.live root q),Table.empty⟩

theorem liftTrace (policy : discipline view m spec root)
    (valid : ∀ out, Reachable m (.running a) out → out.valid spec root)
    (initialState : Aligned view s a.tasks)
    (run : Reachable m (.running a) (.running b)) :
    ∃ t, Trace m view a s b t := by
  generalize last : Tasks.State.running b = z at run
  induction run generalizing b with
  | refl =>
    cases last
    exact ⟨s,.start⟩
  | @step before after prior step ih =>
    subst after
    have move := step
    cases step with
    | schedule active fired =>
      obtain ⟨t,earlier⟩ := ih rfl
      have before := (interleaved initialState earlier).2.1
      obtain ⟨u,coupled⟩ := liftStep policy (valid _ prior) before move
      exact ⟨u,.step earlier coupled⟩

theorem replay_iff (policy : discipline view m spec root)
    (goals : Tasks.AllGoals m spec) (entry : spec.frame root q)
    (init : Aligned view s (startPool root q).tasks) :
    (∃ xs, Selection.Allowed m (startPool root q) xs ∧
      Selection.replay m (startPool root q) xs = some b) ↔
      ∃ t, Trace m view (startPool root q) s b t := by
  rw [← Selection.reachable_iff]
  exact ⟨liftTrace policy (Tasks.sound goals entry) init,
    fun ⟨_,trace⟩ => (interleaved init trace).1⟩

variable {R : Rights.RightsOf Q}

structure Checked (view : View Q V) (m : Machine Q V F) (spec : Spec Q V)
    (R : Rights.RightsOf Q) (root : Nat) (q : Q) (s : SharedHeap.State) : Prop where
  goals : Tasks.AllGoals m spec
  entry : spec.frame root q
  transfers : discipline view m spec root
  init : Aligned view s (startPool root q).tasks
  handles : Rights.Policy R m spec
  replies : Rights.Responsive m spec
  empty : Rights.Empty R q

def liveContract (view : View Q V) (s : SharedHeap.State) (b : Pool Q V) : Prop :=
  ∃ t, Aligned view t b.tasks ∧ t.books.Perm s.books

theorem Checked.correct (ok : Checked view m spec R root q s)
    {out : Tasks.State Q V F} (run : Reachable m (Tasks.initial root q) out) :
    out.valid spec root ∧ Rights.SafeProgress R m spec root out ∧
    match out with
    | .running a => liveContract view s a
    | .exit v => spec.result root v
    | .fault _ => False := by
  have good := Tasks.sound ok.goals ok.entry
  have valid := good _ run
  refine ⟨valid,Rights.soundness ok.goals ok.handles ok.replies ok.entry ok.empty run,?_⟩
  cases out with
  | exit | fault => exact valid
  | running b =>
    obtain ⟨t,trace⟩ := liftTrace ok.transfers good ok.init run
    exact ⟨t,(interleaved ok.init trace).2⟩

theorem Checked.bounded (ok : Checked view m spec R root q s)
    {pay : Q → Nat} (cost : Bound.ranked m spec pay) :
    Bound.finishes m (spec.result root) (pay q) (Tasks.initial root q) :=
  Bound.terminates (R := R) cost (fun _ run =>
    ⟨(ok.correct run).1,(ok.correct run).2.1⟩)

end Makoto.S1.Raw.Full.SharedHeap.Schedule
