import HostMixedCapacityTest

/-! Only the nonzero arm invokes task_current. The main task
    receives its own identifier in slot 20 and the caller retains
    the original host tape, allocation cursor and both handles. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Positive (steps identify)
open EchoParent (SetupSpans noWake wake testZero currentOp)
open EchoReceive (numberLive bitLive numberFree bitFree putOther)
variable {p : Schema.Program} {f g : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a v w : Mutex.Start} {t : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {s s' : Store} {c c' : Raw.Config Raw.Window}

variable {fd : Int} {xs : List Nat}

def taskSlot (s : Store) := EchoReceive.put s 20 (number 1 .U64)

def atCall (a : Mutex.Start) (body : Raw.Block) (z : SetupSpans) (n : Nat) (s : Store) :=
  Mutex.movedTo a (OptionStep.arm body 18 n (wake z) 0) s

def afterCall (a : Mutex.Start) (body : Raw.Block) (z : SetupSpans) (n : Nat) (s : Store) :=
  Mutex.movedTo a (OptionStep.arm body 18 (n+1) (wake z) 1) (taskSlot s)

theorem Local.current (live : Local p f s fd cap) (source : Layout p f body z) :
    Local p f (taskSlot s) fd cap :=
  live.write (by decide : 18 ≤ 20) (by decide) source.taskType rfl (EchoReceive.numberFree ..)

theorem Frame.active (base : Frame p f a) (live : Local p f s fd cap)
    (stack : Raw.Spine Raw.Window) (n : Nat) :
    Listener.Positive.active (Mutex.movedTo a ⟨⟨10,stack,false,false⟩,[],n⟩ s) = true := by
  simp [Listener.Positive.active,Mutex.movedTo,HostBox.commit,Machine.put,
    base.caller.active,base.caller.views,base.saved,base.back,vacant,live.mutex,live.counter]

theorem call (base : Frame p f a) (live : Local p f s fd cap) (source : Layout p f body z)
    (free : s.locals[20]? = some empty) (paid : n < b.steps) :
    identify p b (atCall a body z n s) = some (afterCall a body z n s) := by
  let v := atCall a body z n s
  let w := afterCall a body z n s
  have decl := source.task
  have bare : ∃ g, p.fns[35]? = some g ∧ g.body = none := by
    simp only [EchoParent.current,Option.any_eq_true,Bool.and_eq_true,
      Option.isNone_iff_eq_none] at decl
    exact ⟨decl.choose,decl.choose_spec.1,decl.choose_spec.2.1.1⟩
  obtain ⟨g,fn,bodyless⟩ := bare
  have before : Listener.Positive.active v = true := base.active live _ _
  have whereAt : Listener.Positive.firstCall v = true := rfl
  have vacantSlot : hole v 20 = true := by
    have aux : v.aux 20 = none := by change a.aux 20 = none; rw [base.held]; rfl
    have slot : (store v).locals[20]? = some empty := free
    simp [hole,aux,slot]
  have room : spent Raw.machine b v.ctrl = false := by
    change (true && decide (b.steps ≤ n)) = false
    simp [Nat.not_le.mpr paid]
  have assigned : Raw.Full.assign (store v) ⟨20,[]⟩ (number 1 .U64) = some (taskSlot s) :=
    live.toClean.set (by decide) (numberLive ..)
  have evt : Raw.step Raw.machine p b {} v.ctrl = ⟨.next,.running,w.ctrl⟩ := by
    have fetch : Raw.machine.fetch ⟨wake z,0⟩ =
        some (⟨currentOp,28,z.current⟩,⟨wake z,1⟩) := rfl
    change Raw.step _ _ _ _ (OptionStep.arm body 18 n (wake z) 0) = _
    simp only [Raw.step,OptionStep.arm,Raw.dispatch,fetch,Raw.fetch,currentOp,Raw.locking,
      Bool.false_and,Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega,Raw.plan,
      Raw.invoke,fn,bodyless]
    rfl
  have live' := live.current source
  have after : Listener.Positive.active w = true := base.active live' _ _
  have valid : Calls.shape p w.data.host.calls = true := (base.valid live' _).1
  have written : (store w).locals[20]? = some (number 1 .U64) := live.toClean.atSlot (by decide) _
  have moved : Mutex.movedTo v w.ctrl (taskSlot s) = w := rfl
  have reply : Sync.run Listener.Positive.mainScheduler .taskCurrent =
      (Listener.Positive.mainScheduler,.returned (.num .u64 1)) := rfl
  change identify p b v = some w
  simp only [Listener.Positive.identify,source.task,before,whereAt,vacantSlot,room,reply,Value.num,assigned,
    evt,moved,after,valid,written,beq_self_eq_true,Bool.not_false,Bool.and_self,
    guard,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem task (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (bounded : cap ≠ 0)
    (free : (store a).locals[20]? = some empty) (paid : n+3 ≤ b.steps) :
    let v := chosen a body z n cap
    let w := afterCall a body z (n+2) (compared (store a) cap)
    identify p b v = some w ∧ Listener.Positive.Current p b v w := by
  intro v w
  have hole : (compared (store a) cap).locals[20]? = some empty :=
    (putOther (by decide : 18 ≠ 20)).trans free
  have step : identify p b v = some w := by
    unfold v chosen arm
    rw [if_neg bounded]
    exact call base (live.compared source) source hole paid
  exact ⟨step,Listener.Positive.called step⟩

#print axioms Local.current
#print axioms Frame.active
#print axioms call
#print axioms task
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
