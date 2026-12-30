import HostMixedPollingPoolInitial

/-! The worker prefixes before the fork and the refusal's atomic
    action need no independent cell hypothesis. Use the old word
    present after those turns, which can differ from the word before
    the listener last ran. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
namespace Polling

variable {p : Schema.Program} {f : Func} {m : Mutex.Machine}
    {t r s : Mutex.Table} {v u w child a : Mutex.Start} {st : PoolState emptyObs}
    {i tag : Nat} {act : Mutex.Act}

variable {fd : Int} {cap total : Nat} {body : Raw.Block} {l : Raw.Loop}
    {d : Again.Increment} {k : Option Tasks.TaskId → Mutex.Start}

variable {n minimum slice level : Nat} {worker b : Raw.Budget}
    {o : Heap.Oracle} {service : HostBox.Request emptyObs}

namespace PoolCounter
open Listener.Configured
open Mutex.Accept.Continuous.Duration

theorem unique {x y : Int} (left : CounterAt s x) (right : CounterAt s y) : x = y := by
  have same := left.1.symm.trans right.1
  cases same
  rfl

def Duties (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v child a : Mutex.Start)
    (d : Again.Increment) (t : Mutex.Table) : Prop :=
  Delay.Clean m t ∧ ∀ s, Delay m t (.running s) →
    let no := FirstPair.declined s (offeredAt v body l) child a
    Valid s ∧ Delay.Clean m no ∧
    (∀ r, Delay m no (.running r) → Valid r ∧
      ∃ y, CounterAt r y ∧ Charged p f body l fd cap total m v d r y) ∧
    Granted p f body l fd cap total m v child s

theorem Valid.duties (initial : Valid t) (law : Law m)
    (pending : PendingCharge p f body l fd cap total m v a d)
    (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next) :
    ForkDuties p f body l fd cap total m v child a t ↔
      Duties p f body l fd cap total m v child a d t := by
  let no := fun s => FirstPair.declined s (offeredAt v body l) child a
  have delayed (s) (path : Delay m t (.running s)) (r) (more : Delay m (no s) (.running r)) :
      Valid r :=
    ((initial.delay law path).refusal _ _ _).delay law more
  rw [pending.duties parent bound law.add (fun s path r more => (delayed s path r more).cell)]
  unfold Duties
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun path => ?_
  constructor
  · rintro ⟨⟨clean,go⟩,grant⟩
    refine ⟨initial.delay law path,clean,?_,grant⟩
    intro r more
    have valid := delayed s path r more
    obtain ⟨y,cell⟩ := valid.cell
    exact ⟨valid,y,cell,go r more y cell⟩
  rintro ⟨_,clean,go,grant⟩
  refine ⟨⟨clean,?_⟩,grant⟩
  intro r more y cell
  obtain ⟨_,x,old,charged⟩ := go r more
  rw [unique cell old]
  exact charged

theorem reduce (initial : Valid t)
    (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (pending : PendingCharge p f body l fd cap total
      (installed p service level minimum slice worker b o) v a d) :
    let m := installed p service level minimum slice worker b o
    ForkDuties p f body l fd cap total m v child a t ↔
      Duties p f body l fd cap total m v child a d t :=
  initial.duties resuming pending parent bound

#print axioms unique
#print axioms Valid.duties
#print axioms reduce
end PoolCounter
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
