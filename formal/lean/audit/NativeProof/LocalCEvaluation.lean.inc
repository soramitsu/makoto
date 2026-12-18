import LocalCFrame
import LocalStdioForward

/-!
Preservation for finite, data-dependent evaluation trees. A continuation
chooses the next address, instruction, and control path from the result
actually obtained. Probe operands may use that result. Their own reads
may change later probe behavior, including stopping the measurement.

Only program events are recorded in the conclusion. The two interpreters
execute their own reads, updates and stream operations. No equality of
input traces or assumption of a common final state is needed.
-/
namespace NativeProof.LocalCEvaluation
open LocalCFrame (Action Effect Visible Memory Agree permit evaluate install)
open LocalStdioEffects (Stream flush)
open LocalStdioForward (Call Answer plain checked)

abbrev Files := Nat → Stream
abbrev Policy := Nat → Nat

def put (f : Files) (d : Nat) (s : Stream) : Files :=
  fun i => if i = d then s else f i

def matchesFiles (f g : Files) := ∀ i, i < 4 → flush (f i) = g i

inductive Event where
  | access (a : Action) (e : Effect)
  | output (d : Nat) (c : Call) (answer : Answer)

inductive Tree (α : Type) where
  | done (value : α)
  | stop
  | access (a : Action) (k : Effect → Tree α)
  | probe (a : Action) (k : Effect → Tree α)
  | send (d : Nat) (c : Call) (rc : Option Nat) (k : Answer → Tree α)
  | forward (d : Nat) (c : Call) (rc : Option Nat) (copy : Option (List Nat))
      (late : Bool) (k : Answer → Tree α)
  | log (d : Nat) (c : Call) (rc : Option Nat) (copy : Option (List Nat))
      (late : Bool) (k : Answer → Tree α)

variable {α : Type}

inductive Eval (p : Policy) :
    Tree α → Memory → Files → α → Memory → Files → List Event → Prop where
  | done {x m f} : Eval p (.done x) m f x m f []
  | access {a k m f e x u g es}
      (got : evaluate m a = some e)
      (next : Eval p (k e) (install m a e) f x u g es) :
      Eval p (.access a k) m f x u g (.access a e :: es)
  | probe {a k m f e x u g es}
      (got : evaluate m a = some e)
      (next : Eval p (k e) (install m a e) f x u g es) :
      Eval p (.probe a k) m f x u g es
  | send {d c rc k m f s ans x u g es}
      (got : plain p (f d) c rc = some (s,ans))
      (next : Eval p (k ans) m (put f d s) x u g es) :
      Eval p (.send d c rc k) m f x u g (.output d c ans :: es)
  | forward {d c rc copy late k m f s ans hook x u g es}
      (got : checked p (f d) c rc copy late = .done s ans hook)
      (next : Eval p (k ans) m (put f d s) x u g es) :
      Eval p (.forward d c rc copy late k) m f x u g (.output d c ans :: es)
  | log {d c rc copy late k m f s ans hook x u g es}
      (got : checked p (f d) c rc copy late = .done s ans hook)
      (next : Eval p (k ans) m (put f d s) x u g es) :
      Eval p (.log d c rc copy late k) m f x u g es

-- Static refinement rules. In particular every result of an inserted
-- read has to project to the same original continuation. A failed extra
-- check is allowed to stop, never to return a substitute result.
inductive Inserts (v : Visible) : Tree α → Tree α → Prop where
  | done {x} : Inserts v (.done x) (.done x)
  | stop {t} : Inserts v t .stop
  | access {a k l} (ok : permit v .program a = true)
      (next : ∀ e, Inserts v (k e) (l e)) : Inserts v (.access a k) (.access a l)
  | probe {t a l} (ok : permit v .probe a = true)
      (next : ∀ e, Inserts v t (l e)) : Inserts v t (.probe a l)
  | forward {d c rc copy late k l} (pub : d < 4)
      (next : ∀ ans, Inserts v (k ans) (l ans)) :
      Inserts v (.send d c rc k) (.forward d c rc copy late l)
  | log {t d c rc copy late l} (priv : 4 ≤ d)
      (next : ∀ ans, Inserts v t (l ans)) : Inserts v t (.log d c rc copy late l)

theorem preserved {v : Visible} {r w : Tree α} {p : Policy} {m t u : Memory}
    {f g h : Files} {x : α} {es : List Event}
    (added : Inserts v r w) (mem : Agree v m t) (io : matchesFiles f g)
    (exec : Eval p w t g x u h es) :
    ∃ m' f', Eval p r m f x m' f' es ∧ Agree v m' u ∧ matchesFiles f' h := by
  induction added generalizing m t f g es with
  | done =>
    cases exec
    exact ⟨_, _, .done, mem, io⟩
  | stop => cases exec
  | access ok _ ih =>
    cases exec with
    | access got next =>
      obtain ⟨read, step⟩ := LocalCFrame.program_step mem ok
      obtain ⟨_, _, run, endMem, endIO⟩ := ih _ (step _) io next
      exact ⟨_, _, .access (read.trans got) run, endMem, endIO⟩
  | probe ok _ ih =>
    cases exec with
    | probe got next =>
      exact ih _ (fun i hi => (mem i hi).trans (LocalCFrame.probe_step ok t _ i hi)) io next
  | @forward d c rc copy late k l pub _ ih =>
    cases exec with
    | @forward _ _ _ _ _ _ _ _ s ans hook _ _ _ _ got next =>
      rw [← io d pub] at got
      obtain ⟨s', _, _, wrote, same, _⟩ := LocalStdioForward.forwarded got
      have files : matchesFiles (put f d s') (put g d s) := by
        intro i hi
        by_cases eq : i = d
        · simp [put, eq, same]
        · simp [put, eq, io i hi]
      obtain ⟨_, _, run, endMem, endIO⟩ := ih _ mem files next
      exact ⟨_, _, .send wrote run, endMem, endIO⟩
  | @log t' d _ _ _ _ _ priv _ ih =>
    cases exec with
    | log got next =>
      refine ih _ mem ?_ next
      intro i hi
      have ne : i ≠ d := by omega
      simp [put, ne, io i hi]

run_cmd checkNativeProofAxioms ``preserved

end NativeProof.LocalCEvaluation
