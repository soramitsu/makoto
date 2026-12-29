import HostCellPrefixAction

/-! One byte reaches a genuine lock request with nine ticks left for
    the callback, whose helper exceeds the remaining depth. Two bytes
    stop at site 27, and three or more stop in the nested parser. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


def Callback (p : Schema.Program) (body : EchoStart.Body) (w y : Start) : Prop :=
  y.ctrl.ticks = 54 ∧ Buffer.residual y.ctrl = ⟨9,1⟩ ∧
  Buffer.lock p y = .withLock 1 2 (Buffer.call p (Buffer.residual y.ctrl)
    (Buffer.request w) (Buffer.up y body)) ∧
  Buffer.callback p (Buffer.residual y.ctrl) (Buffer.request w) (EchoLock.stats 0 0) = .error .limit ∧
  ∃ code, Raw.step Raw.machine p root.budget {} y.ctrl =
      ⟨.call,.running,EchoLock.child (Buffer.up y body).ctrl code⟩ ∧
    (Raw.step Raw.machine p root.budget {} (EchoLock.child (Buffer.up y body).ctrl code)).status =
      .abort .depth

def Missing (p : Schema.Program) (w : Start) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (t : Store) (q : Positive.Suspended) : Prop :=
  Long p w body inner t q ∨
  ∃ v, Short p w body inner t q v ∧
    ((Positive.used w = 2 ∧ v.ctrl.ticks = 63 ∧ action p q = .fault .limit ∧
      ∃ c m, Buffer.run p 4 v.ctrl v.data.host = some (.cutoff c m) ∧
        Buffer.Limit v.ctrl v.data.host c m ∧ c.ticks = 64 ∧ place Raw.machine c.live.stack = 27) ∨
     (Positive.used w = 1 ∧ v.ctrl.ticks = 50 ∧
      ∃ c m stmt, let y := Buffer.update v c m
        Buffer.run p 4 v.ctrl v.data.host = some (.done c m) ∧
          Buffer.AtLock p w v body stmt y ∧ action p q = Buffer.lock p y ∧ Callback p body w y))

def Faults (p : Schema.Program) (q : Positive.Suspended) : Prop :=
  ∀ (a : Table), a.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ →
    ∀ out, Tasks.Fire (machine p) a 2 14 (action p q) out ↔ out = .fault .limit

variable {p : Schema.Program} {f frame sender : Func} {w v z child : Start} {t : Store}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {code : Raw.Block} {q : Positive.Suspended}
    {bs : List UInt8} {chain : Chain} {next : Span} {sp : EchoFrameCall.Spans} {a : Table}


theorem failed (cut : action p q = .fault .limit) : Faults p q := by
  intro a _ out
  rw [cut]
  constructor
  · intro fire; cases fire; rfl
  · rintro rfl; exact .fault

theorem callback {stmt : Stmt} {y : Start} (ok : Buffer.check p = true)
    (live : Buffer.AtLock p w v body stmt y) (time : v.ctrl.ticks = 50) :
    Callback p body w y := by
  have tick : y.ctrl.ticks = 54 := by rw [live.state,Buffer.cursor,time]; rfl
  have room : y.ctrl.ticks < 64 := by omega
  have bound : Buffer.residual y.ctrl = ⟨9,1⟩ := by rw [Buffer.residual,tick,live.below]; rfl
  obtain ⟨code,step,abort⟩ := Buffer.failure ok live room
  rw [if_neg (by omega : y.ctrl.ticks + 1 ≠ 64)] at abort
  exact ⟨tick,bound,(Buffer.acquired live room).1,
    (Buffer.denied (old := EchoLock.stats 0 0) ok live (by decide)).2,code,step,abort⟩

theorem missing (point : EchoHandoff.Bridge p f frame sender body next sp inner)
    (ok : Buffer.check p = true) (layoutOK : inspect p = true)
    (d : Child.Dispatch p f body z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (entry : Positive.Entry p w body frame inner code t q)
    (miss : 10 ∉ Positive.prefixBytes w) (out : Parser.Outcome p w body inner t q) :
    Missing p w body inner t q ∧ Faults p q := by
  rcases parser layoutOK read entry miss out with long|⟨v,short⟩
  · exact ⟨.inl long,failed long.2.1⟩
  have ⟨back,restored,zero,answer,times⟩ := short
  rcases Buffer.reached point ok d read restored zero with ⟨c,m,done,cut⟩|⟨c,m,stmt,done,live⟩
  · have stop : action p q = .fault .limit := by simp [action,back,answer,done]
    have hit := cut.1
    have two : Positive.used w = 2 ∧ v.ctrl.ticks = 63 := by rcases times with h|h <;> omega
    have pc := cut.2.2.2.1
    rw [two.2] at pc
    exact ⟨.inr ⟨v,short,.inl ⟨two.1,two.2,stop,c,m,done,cut,cut.2.1,pc⟩⟩,failed stop⟩
  · let y := Buffer.update v c m
    have lock : action p q = Buffer.lock p y := by simp [action,back,answer,done,y]
    have room : v.ctrl.ticks + 4 ≤ 64 := by
      have x := live.inside
      rw [live.state] at x
      exact x
    have one : Positive.used w = 1 ∧ v.ctrl.ticks = 50 := by rcases times with h|h <;> omega
    refine ⟨.inr ⟨v,short,.inr ⟨one.1,one.2,c,m,stmt,done,live,lock,callback ok live one.2⟩⟩,?_⟩
    intro a cell out
    rw [lock]
    exact Buffer.firing ok live cell (by decide) _ out

#print axioms failed
#print axioms callback
#print axioms missing
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
