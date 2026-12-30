import HostMixedCapacityBudget
import HostMixedFirstReplies

/-! Connect unbounded retry paths to the complete set of scheduler
    choices after each successful launch. Each failed read preserves
    the fresh task index. A declined offer still has only the parent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Response
open Offset.Alone
open Listener.Configured (time send)
variable {p : Schema.Program} {minimum slice level n : Nat} {worker b : Raw.Budget}
    {o : Heap.Oracle} {a v : Mutex.Start} {t s : Mutex.Table} {m d : Mutex.Machine}

theorem Retry.jobs (path : Retry p level minimum slice t a n s v) (one : Only t a) :
    Only s v ∧ s.tasks.next = t.tasks.next := by
  induction path with
  | first => exact ⟨one,rfl⟩
  | more _ _ ih => exact ⟨ih.1.resume _,ih.2⟩

def offered (p : Schema.Program) (level : Nat) (worker : Raw.Budget)
    (m d : Mutex.Machine) (s : Mutex.Table) (v : Mutex.Start) : Prop :=
  match send p ⟨v.ctrl.ticks+5,level⟩ worker v with
  | some (w,c) => FirstPair.replies d s c (Mutex.Accept.back w)
  | none => Enabled d s (m.dispatch v)

theorem splitOffer (one : Only s v) (fresh : s.tasks.next ≠ 1) (wide : 5 ≤ slice) :
    branches p level minimum slice worker m d s v ↔ offered p level worker m d s v := by
  refine (forkAt wide).trans ?_
  unfold offered
  cases send p ⟨v.ctrl.ticks+5,level⟩ worker v with
  | none => rfl
  | some pair =>
    obtain ⟨w,c⟩ := pair
    exact FirstPair.forked one fresh c (Mutex.Accept.back w)

def outcomes (p : Schema.Program) (level : Nat) (worker : Raw.Budget)
    (m d : Mutex.Machine) (t : Mutex.Table) (a : Mutex.Start) : Prop :=
  ∀ n s v, Retry p level 0 48 t a n s v →
    (attempt p level 0 48 v = none → Enabled d s (m.dispatch v)) ∧
    ∀ w x, attempt p level 0 48 v = some (false,w,x) →
      offered p level worker m d (s.resume 1 10 w) w

theorem responses (one : Only t a) (fresh : t.tasks.next ≠ 1) (wide : 48 ≤ slice) :
    Ends p level minimum slice worker m d t a ↔ outcomes p level worker m d t a := by
  refine (sameEnds (floor := 0) (steps := 48) wide (Nat.le_refl _)).trans ?_
  refine forall_congr' fun n => forall_congr' fun s => forall_congr' fun v => ?_
  refine forall_congr' fun path => and_congr Iff.rfl ?_
  obtain ⟨only,idx⟩ := Retry.jobs path one
  have free : s.tasks.next ≠ 1 := idx ▸ fresh
  exact forall_congr' fun w => forall_congr' fun _ => forall_congr' fun _ =>
    splitOffer (only.resume w) free (by decide)

theorem afterRetries (ready : Waiting p level a) (only : Only t a)
    (fresh : t.tasks.next ≠ 1) (wide : 48 ≤ slice) :
    let d := control p level minimum slice worker b o m
    Offset.Alone.Safe d (.running t) ↔ outcomes p level worker m d t a :=
  (endpoints ready only).trans (responses only fresh wide)

#print axioms Retry.jobs
#print axioms splitOffer
#print axioms responses
#print axioms afterRetries
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Response
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
