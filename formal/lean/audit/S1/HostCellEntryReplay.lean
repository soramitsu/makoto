import HostCellEntryWalk
import HostTimeAllowance

/-! A successful constructor search has exactly the same ordinary
    effects as the engine. The original engine rejects the missing
    operation at its actual site and clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : HostLive.Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

theorem replay (hit : Hit p f b o q) (lt : k < n)
    (path : Live Raw.machine (engine obs o) p f b k c s q.ctrl q.data) :
    c.ticks < b.steps ∧ seek p f b o n c s = some q ∧
    drive Raw.machine (engine obs o) p f b n c s =
      .rejected .invalid (Raw.Full.place Raw.machine q.ctrl.live.stack) (q.ctrl.ticks+1) := by
  generalize hc : q.ctrl = z at path
  generalize hd : q.data = u at path
  induction path generalizing n with
  | here =>
    cases hc
    cases hd
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨d,ok⟩ := hit.made
      have blank : (⟨q.ctrl,q.data,fun _ => none⟩ : Node obs) = q := by
        rw [← funext hit.blank]
      have time := hit.time
      have room : spent Raw.machine b q.ctrl = false := by unfold spent; split <;> simp [time]
      refine ⟨time,?_,?_⟩
      · rw [seek]
        simp [time,guard,hit.stopped,boundary,blank,ok]
      · rw [drive,if_neg (by simp [room]),hit.stopped]
  | @more k c z s u d go _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨time,tail,stop⟩ := ih (n := n) (by omega) hc hd
      have early := Nat.lt_of_le_of_lt (Sequence.later _) time
      have room : spent Raw.machine b c = false := by unfold spent; split <;> simp [early]
      obtain ⟨effect,shape,status,result⟩ := go
      refine ⟨early,?_,?_⟩
      · rw [seek]
        simp [early,guard,effect,shape,status,result,tail]
      · simp only [drive,room,Bool.false_eq_true,ite_false,effect,shape,ite_true,status,result,stop]
        rfl

theorem exactSearch : seek p f b o n c s = some q ↔ Arrives p f b o n c s q := by
  refine ⟨found,?_⟩
  rintro ⟨hit,_,lt,run⟩
  exact (replay hit lt run).2.1

#print axioms replay
#print axioms exactSearch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
