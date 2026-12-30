import HostMixedCapacityStore

/-! Execute ordinary instructions in the listener path checker.
    An assignment or branch consumes a tick. Leaving a completed arm
    restores the outer window at the same tick count. -/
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

variable {fd : Int} {i : Nat} {tail : Raw.Spine Raw.Window}
    {loc : Schema.Span} {xs : List Nat}

def cursor (body : Raw.Block) (i : Nat) (tail : Raw.Spine Raw.Window) (n : Nat) :
    Raw.Config Raw.Window :=
  ⟨⟨10,.block ⟨body,i⟩ :: tail,false,false⟩,[],n⟩

theorem ordinary {kind : StmtKind} {ad : Raw.Advice} {mark : Raw.Mark}
    (base : Frame p f a) (valid : Local p f s' fd cap)
    (read : body[i]? = some ⟨kind,k,loc⟩) (paid : n < b.steps)
    (quiet : Machine.marked p kind = false)
    (plain : HostReserve.marked p kind = false) (heap : HostBox.marked p kind = false)
    (act : Machine.perform p
      (EchoParent.action a.data.host.calls s a.data.host.world a.data.host.tape) kind =
      .ok ⟨EchoParent.action a.data.host.calls s' a.data.host.world a.data.host.tape,ad,none⟩)
    (next : Raw.step Raw.machine p b ad (cursor body i tail n) = ⟨mark,.running,c'⟩) :
    steps b p f (k::xs) (Mutex.movedTo a (cursor body i tail n) s) =
      steps b p f xs (Mutex.movedTo a c' s') := by
  let q := Mutex.movedTo a (cursor body i tail n) s
  let u := Mutex.movedTo a c' s'
  have fetch : Raw.machine.fetch ⟨body,i⟩ = some (⟨kind,k,loc⟩,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  have off : HostReserve.VC.atTop Raw.machine (Machine.marked p) q.ctrl.live.stack = false := by
    change HostReserve.VC.atTop _ _ (.block ⟨body,i⟩ :: tail) = _
    simp [HostReserve.VC.atTop,fetch,quiet]
  have here : Raw.Full.place Raw.machine q.ctrl.live.stack = k ∧ Mutex.independent p q.ctrl.live.stack = true ∧
      spent Raw.machine b q.ctrl = false := by
    change Raw.Full.place _ (.block ⟨body,i⟩ :: tail) = k ∧
      Mutex.independent p (.block ⟨body,i⟩ :: tail) = true ∧ spent _ _ (cursor body i tail n) = false
    simp [Raw.Full.place,Mutex.independent,spent,cursor,fetch,Nat.not_le.mpr paid,plain,heap]
  have done : effectAt Raw.machine (Mutex.generic grant) p f q.data q.ctrl.live.stack =
      .ok ⟨u.data,ad,none⟩ := by
    change effectAt _ _ _ _ q.data (.block ⟨body,i⟩ :: tail) = _
    simp only [effectAt,fetch,Mutex.generic,HostReserve.engine,HostReserve.perform,plain,
      Bool.false_eq_true,ite_false,HostBox.perform,heap]
    have did : Machine.perform p q.data.host kind = _ := act
    rw [did]
    rfl
  have evt : Raw.step Raw.machine p b ad q.ctrl = ⟨mark,.running,c'⟩ := next
  have typed : (Mutex.generic grant).shape p f u.data = true := (base.valid valid c').1
  have clear : vacant u.data = true := (base.valid valid c').2
  have stream : u.data.next = q.data.next ∧ u.data.stock = q.data.stock := ⟨rfl,rfl⟩
  change steps b p f (k::xs) q = _
  rw [Listener.Positive.steps]
  simp only [runPathAt,off,here.1,here.2.1,here.2.2,done,typed,evt,clear,stream.1,stream.2,
    beq_self_eq_true,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some,Option.isNone_none]
  rfl

theorem bind {dst : Nat} {rv : Schema.Rvalue}
    (base : Frame p f a) (valid : Local p f s' fd cap)
    (read : body[i]? = some ⟨.Let dst rv,k,loc⟩) (paid : n < b.steps)
    (act : Machine.perform p
      (EchoParent.action a.data.host.calls s a.data.host.world a.data.host.tape) (.Let dst rv) =
      .ok {data := EchoParent.action a.data.host.calls s' a.data.host.world a.data.host.tape}) :
    steps b p f (k::xs) (Mutex.movedTo a (cursor body i tail n) s) =
      steps b p f xs (Mutex.movedTo a (cursor body (i+1) tail (n+1)) s') := by
  apply ordinary (mark := .next) (ad := {}) base valid read paid rfl rfl rfl act
  have fetch : Raw.machine.fetch ⟨body,i⟩ = some (⟨.Let dst rv,k,loc⟩,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  simp only [Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega]
  rfl

theorem pop (base : Frame p f a) (valid : Local p f s fd cap)
    (read : body[i]? = none) (next : Raw.Window) (b : Raw.Budget) (n : Nat) :
    steps b p f (0::xs) (Mutex.movedTo a (cursor body i [.block next] n) s) =
      steps b p f xs (Mutex.movedTo a (OptionStep.frame next.body next.pc n) s) := by
  let v := Mutex.movedTo a (cursor body i [.block next] n) s
  have fetch : Raw.machine.fetch ⟨body,i⟩ = none := by simp [Raw.machine,Raw.advance,read]
  have typed : (Mutex.generic grant).shape p f v.data = true := (base.valid valid _).1
  have clear : vacant v.data = true := (base.valid valid _).2
  change steps b p f (0::xs) v = _
  have eq : v.ctrl = cursor body i [.block next] n := rfl
  rw [Listener.Positive.steps]
  simp only [runPathAt,eq,cursor,HostReserve.VC.atTop,fetch,Raw.Full.place,Mutex.independent,
    spent,effectAt,Raw.step,Raw.dispatch,Raw.fetch,Raw.moving,typed,clear,
    Option.map_none,Option.getD_none,Option.isSome_none,Option.isNone_none,
    beq_self_eq_true,Bool.not_false,Bool.false_and,Bool.and_self,
    guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  rfl

#print axioms ordinary
#print axioms bind
#print axioms pop
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
