import HostMixedShutdownWorkerArrivals

/-! The worker's actual atomic continuation supplies the clock, the saved
    callers and the host tape. Only the scalar locals below will vary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

abbrev state (e : Continuous.Counter) := e.before.data.host
abbrev initial (e : Continuous.Counter) := (state e).calls.live.store

def put (e : Continuous.Counter) (s : Store) : Mem :=
  {state e with calls := HostLive.Machine.put (state e).calls s}

def fetched (e : Continuous.Counter) (old : Int) :=
  EchoCounter.put (initial e) 35 (EchoCounter.word old)

def kept (e : Continuous.Counter) (old : Int) :=
  EchoCounter.put (fetched e old) 36 (EchoCounter.word old)

def tested (e : Continuous.Counter) (old y : Int) :=
  EchoCounter.put (kept e old) 37 (bit (decide (y ≠ 0)))

def atPC (e : Continuous.Counter) (code : Raw.Block) (pc tick : Nat) :=
  EchoStart.cursor e.after.saved tick [.block ⟨code,pc⟩]

def resumed (e : Continuous.Counter) (old : Int) := e.k 35 (EchoCounter.word old)

structure Ready (p : Schema.Program) (b : Raw.Budget) (e : Continuous.Counter)
    (g : Func) (code : Raw.Block) (sp : Nat → Span) (y : Int) : Prop where
  accepts : EchoClose.accepts p = true
  caller : EchoReceive.Caller p g (state e).calls
  layout : EchoClose.layout p g = true
  suffix : code.drop 4 = EchoClose.suffix sp
  live : e.after.live = ⟨7,[.block ⟨code,7⟩],false,false⟩
  paid : e.after.ticks ≠ 0
  room : e.after.ticks + 7 + (decide (y ≠ 0)).toNat ≤ b.steps
  held : (e.before.aux 1).isSome = true
  left : e.before.aux 9 = none
  right : e.before.aux 14 = none
  alignedAt : aligned b e.after (state e) = true
  shape : eng.shape p g (state e) = true
  parentAt : (initial e).locals[3]? = some (EchoCounter.word y)
  capacity : 37 < (initial e).locals.length
  free : EchoClose.Free (initial e)
  back : (state e).calls.live.back = []
  waiting : (state e).calls.saved ≠ []

theorem Ready.control (r : Ready p b e g code sp y) :
    e.after = atPC e code 7 e.after.ticks := by
  unfold atPC EchoStart.cursor
  rw [← r.live]

theorem Ready.site (r : Ready p b e g code sp y) (n : Nat) :
    code[4+n]? = (EchoClose.suffix sp)[n]? := by
  rw [← List.getElem?_drop,r.suffix]

theorem Ready.typedAt (r : Ready p b e g code sp y) :
    typed p g (initial e) = true := by
  have shape := r.shape
  simp only [eng,HostLive.Machine.engine,Calls.shape,Calls.State.acts,r.caller.active,
    r.caller.fn,List.all_cons,Bool.and_eq_true] at shape
  exact shape.1

theorem Ready.consistent (r : Ready p b e g code sp y)
    (fit : typed p g s = true) (tick : Nat) (tail : Raw.Spine Raw.Window) :
    (aligned b (EchoStart.cursor e.after.saved tick tail) (put e s) &&
      eng.shape p g (put e s)) = true := by
  have shape := r.shape
  simp only [eng,HostLive.Machine.engine,Calls.shape,Calls.State.acts,r.caller.active,
    r.caller.fn,List.all_cons,Bool.and_eq_true] at shape
  have alignedAt := r.alignedAt
  rw [aligned,r.live] at alignedAt
  rw [Bool.and_eq_true]
  exact ⟨alignedAt,by simpa only [eng,HostLive.Machine.engine,Calls.shape,Calls.State.acts,
    put,HostLive.Machine.put,r.caller.active,r.caller.fn,List.all_cons,fit,
    Bool.true_and] using shape.2⟩

#print axioms Ready.control
#print axioms Ready.site
#print axioms Ready.typedAt
#print axioms Ready.consistent

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
