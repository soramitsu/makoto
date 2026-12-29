import HostCellContinuousLock

/-! A scheduler reply transports the private callback charge.
    The Core return value is still unit. The worker resumes at the
    unlocked cursor with the callback ticks included. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.PostCount (allowance)
open EchoLock (Request stats)
open EchoLock.Record (Word word recValue)
open Buffer (fuel)
open EchoLock.Context (resume Unlock)

def report (ticks : Nat) := number ticks .Usize

def pay (p : Schema.Program) (b : Raw.Budget) (req : Request) (old : EchoLock.V) :
    Except Raw.Full.Fault (EchoLock.V × EchoLock.V) :=
  match Calls.enter p 13 (EchoLock.arguments req old) b (fuel b) with
  | .rejected why _ _ => .error why
  | .success out => match out.memory.live.store.locals[0]? with
    | none => .error .invalid
    | some new => .ok (new,report out.state.ticks)

def back (d : Lock) (ticks : Nat) : Start :=
  {d.node with ctrl := resume d.parent ticks}

def call (p : Schema.Program) (total : Raw.Budget) (d : Lock) :
    Tasks.Lock Start EchoLock.V Raw.Full.Fault where
  body old _ out := pay p (allowance total d.node) d.request old = out
  requires old := EchoLock.statsValue old = true
  ensures old new receipt := ∃ o,
    EchoLock.Evidence p (allowance total d.node) (fuel (allowance total d.node))
      d.request old new Raw.Full.unit o ∧ receipt = report o.state.ticks
  resume v := back d ((Calls.word v).getD 0)

variable {p : Schema.Program} {total : Raw.Budget} {n : Nat} {w : Start} {d : Lock}
    {r s : Int}

theorem resumes (ticks : Nat) :
    (call p total d).resume (report ticks) = back d ticks := by
  simp [call,report,number,Calls.word]

structure Update (p : Schema.Program) (total : Raw.Budget) (d : Lock)
    (old new : EchoLock.V) (ticks : Nat) : Prop where
  paid : pay p (allowance total d.node) d.request old = .ok (new,report ticks)
  valid : StatsRefinement.Valid p 2 new
  clock : (back d ticks).ctrl.ticks = d.node.ctrl.ticks + 1 + ticks
  limit : (back d ticks).ctrl.ticks ≤ total.steps
  data : (back d ticks).data = d.node.data
  held : (back d ticks).aux = d.node.aux
  proof : ∃ code o,
    EchoLock.Evidence p (allowance total d.node) (fuel (allowance total d.node))
      d.request old new Raw.Full.unit o ∧ o.state.ticks = ticks ∧
    Raw.step Raw.machine p total {} d.node.ctrl = ⟨.call,.running,EchoLock.child d.parent code⟩ ∧
    Unlock Raw.machine p total (EchoLock.child d.parent code) (back d ticks).ctrl o.choices

theorem charged (h : Reached p total n w d) (valid : EchoLock.statsValue (stats r s) = true) :
    ∃ x y ticks, d.request.got = EchoLock.Record.word x ∧ d.request.put = EchoLock.Record.word y ∧
    Word x ∧ Word y ∧ Update p total d (stats r s) (recValue r s x y) ticks := by
  obtain ⟨cur,tail,stmt,next,top,found,_,capture,parent⟩ := h.site
  obtain ⟨x,y,got,put,hx,hy⟩ := EchoLock.Record.numbers capture
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural h.recognized
  obtain ⟨⟨hr,hs⟩,_⟩ := by simpa only [EchoLock.statsValue,stats,number,Bool.and_eq_true]
    using valid
  have time := h.time
  have depth := h.depth
  simp only [allowance] at time depth
  obtain ⟨code,called,transfer⟩ := EchoLock.acquire (b := total) capture top found (by omega) (by omega)
  rw [← parent] at transfer
  let b := allowance total d.node
  have enough : 26 ≤ fuel b := by have := h.time; unfold fuel b; omega
  obtain ⟨o,run,unit,slot⟩ := EchoLock.Record.window shape hr hs hx hy h.depth h.time enough
  have exec : Calls.enter p 13 (EchoLock.arguments d.request (stats r s)) b (fuel b) = .success o := by
    rw [EchoLock.arguments,got,put]
    exact run
  have answer : EchoLock.run p b (fuel b) d.request (stats r s) = .ok (recValue r s x y,Raw.Full.unit) := by
    simp [EchoLock.run,exec,slot,unit]
  have good := EchoLock.Record.updated shape.stats hr hs hx hy
  obtain ⟨_,_,_,v,ev,within,unlock⟩ := Nested.After.PostCount.finished h.budget h.depth
    (code := code) called (EchoLock.captured capture).1 valid good answer
  refine ⟨x,y,v.state.ticks,got,put,hx,hy,?_,good,?_,within,rfl,rfl,code,v,ev,rfl,transfer,unlock⟩
  · simp [pay,ev.execution,ev.exclusive]
  · change d.parent.ticks + v.state.ticks = _
    rw [h.clock]

#print axioms resumes
#print axioms charged

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
