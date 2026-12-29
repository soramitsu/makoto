import HostCellEntryListener

/-! A recorded transcript describes its originating tape. Recover
    the consumed prefix at each step from the actual host effect. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

theorem joinLog {xs ys : Log} (before : agrees rs xs)
    (after : agrees (unused rs xs) ys) : agrees rs (xs ++ ys) := by
  induction xs generalizing rs with
  | nil => exact after
  | cons x xs ih =>
    obtain ⟨a,r⟩ := x
    exact ⟨before.1,ih before.2 after⟩

theorem recorded (ok : scan p f b o n c s = some r) : agrees s.host.tape r.log := by
  induction n generalizing c s r with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
    obtain ⟨_,⟨plain,_⟩,ok⟩ := ok
    have first : agrees s.host.tape (record s (ask p s c.live.stack)) := by
      cases ask p s c.live.stack
      · trivial
      · exact ⟨rfl,trivial⟩
    split at ok <;> try contradiction
    · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,_,_,rfl⟩ := ok
      trivial
    · rename_i d ran
      simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
      obtain ⟨_,_,ok⟩ := ok
      split at ok <;> try contradiction
      · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,_,rfl⟩ := ok
        exact first
      · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨next,seen,rfl⟩ := ok
        have eq := effect (f := f) plain first s.next s.stock o o
        rw [show replace s s.host.tape s.next s.stock = s by rfl,ran] at eq
        have tape := congrArg (fun a : HostBox.Change obs => a.data.host.tape) (Except.ok.inj eq)
        apply joinLog first
        change d.data.host.tape = unused s.host.tape (record s (ask p s c.live.stack)) at tape
        rw [← tape]
        exact ih seen

theorem originalTape (ok : capture p a = some r) : agrees a.tape r.log := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,seen⟩ := ok
  exact recorded seen

#print axioms joinLog
#print axioms recorded
#print axioms originalTape
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
