import HostMixedPollingDelay

/-! Resolve both spawn outcomes after arbitrary worker turns. The
    fresh child id belongs to the pool at firing time. Consume the
    local return on each branch without assuming the parent is alone. -/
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

theorem Delay.forks (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (turn : m.dispatch v = .spawn 14 child k) :
    Offset.Alone.Safe m (.running t) ↔ Delay.Clean m t ∧
      ∀ s, Delay m t (.running s) →
        Offset.Alone.Safe m (.running (Tasks.Selection.fork s 1 10 14 child k false)) ∧
        Offset.Alone.Safe m (.running (Tasks.Selection.fork s 1 10 14 child k true)) := by
  rw [Delay.enabled parent bound turn (fun _ _ => ⟨_,.spawnNo⟩)]
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun _ => ?_
  constructor
  · intro outcomes
    exact ⟨outcomes _ .spawnNo,outcomes _ .spawnYes⟩
  rintro ⟨no,yes⟩ _ fire
  cases fire
  · exact no
  exact yes

theorem Delay.granted (bound : 1 < s.tasks.next) (child : Mutex.Start)
    (turn : m.dispatch (Mutex.Accept.back u (some s.tasks.next)) = .next w) :
    let r := Tasks.Selection.fork s 1 10 14 child (Mutex.Accept.back u) true
    let g := FirstPair.admitted s u child w
    (Offset.Alone.Safe m (.running r) ↔ Offset.Alone.Safe m (.running g)) ∧
      g.tasks.read 1 = some (.live 10 w) ∧ g.tasks.read s.tasks.next = some (.live 14 child) ∧
      g.tasks.next = s.tasks.next+1 := by
  intro r g
  have parent : r.tasks.read 1 = some (.live 10 (Mutex.Accept.back u (some s.tasks.next))) := by
    simp [r,Tasks.Selection.fork,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,
      Nat.ne_of_lt bound]
  refine ⟨FirstPair.consume parent (Nat.lt_succ_of_lt bound) turn,rfl,?_,rfl⟩
  simp [g,FirstPair.admitted,Tasks.Selection.fork,Tasks.Pool.resume,Tasks.Table.push,
    Tasks.Table.put,Nat.ne_of_gt bound]

structure PendingCharge (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v a : Mutex.Start)
    (d : Again.Increment) : Prop where
  refused : m.dispatch (Mutex.Accept.back (offeredAt v body l) none) = .next a
  charge : m.dispatch a = .atomic 2 3 (EchoCounter.op .failed d.resume)
  rejoin : ∀ y, Raw.Data.inRange .U64 y = true →
    ∃ w, m.dispatch (d.resume 42 (EchoCounter.word y)) = .next w ∧
      w.ctrl.ticks = v.ctrl.ticks+13 ∧ Ready p f body l fd cap total w

def Granted (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v child : Mutex.Start) (s : Mutex.Table) :=
  let u := offeredAt v body l
  ∃ w, m.dispatch (Mutex.Accept.back u (some s.tasks.next)) = .next w ∧
    w.ctrl.ticks = v.ctrl.ticks+9 ∧ Ready p f body l fd cap total w ∧
    let g := FirstPair.admitted s u child w
    g.tasks.read 1 = some (.live 10 w) ∧ g.tasks.read s.tasks.next = some (.live 14 child) ∧
      g.tasks.next = s.tasks.next+1 ∧ Offset.Alone.Safe m (.running g)

theorem Restores.scheduled (h : Restores p f body l fd cap total m v child)
    (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next) :
    ∃ a d, PendingCharge p f body l fd cap total m v a d ∧
      (Offset.Alone.Safe m (.running t) ↔ Delay.Clean m t ∧
        ∀ s, Delay m t (.running s) →
          Offset.Alone.Safe m (.running (FirstPair.declined s (offeredAt v body l) child a)) ∧
          Granted p f body l fd cap total m v child s) := by
  obtain ⟨a,d,refuse,charge,rejoin⟩ := h.refusal
  refine ⟨a,d,⟨refuse,charge,rejoin⟩,?_⟩
  rw [Delay.forks parent bound h.launch]
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun path => ?_
  have fresh := (path.live parent bound).2
  let u := offeredAt v body l
  let r := Tasks.Selection.fork s 1 10 14 child (Mutex.Accept.back u) false
  have live : r.tasks.read 1 = some (.live 10 (Mutex.Accept.back u none)) := rfl
  refine and_congr (FirstPair.consume live fresh refuse) ?_
  constructor
  · intro safe
    obtain ⟨w,step,ticks,ready⟩ := h.grant s.tasks.next
    obtain ⟨iff,main,worker,next⟩ := Delay.granted fresh child step
    exact ⟨w,step,ticks,ready,main,worker,next,iff.mp safe⟩
  rintro ⟨w,step,_,_,_,_,_,safe⟩
  exact (Delay.granted fresh child step).1.mpr safe

#print axioms Delay.forks
#print axioms Delay.granted
#print axioms Restores.scheduled
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
