import HostMixedShutdownWritebackMemory

/-! Use the shift's local guard observations to charge each step
    against the service budget and preserve its actual search rank. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}

def real (x : Context) (c : Config) : Config :=
  Scan.Nested.Lift.embed x.offset (x.caller::x.below) c

def Safe (p : Schema.Program) (g f : Func) (worker : Raw.Budget) (x : Context) :=
  ∀ (c : Config) s, c.live.fid = 6 → c.live.unlock = false → typed p f s = true →
    alignedService p g worker (real x c) (active x s) = true

def Quiet (p : Schema.Program) (g : Func) (worker : Raw.Budget)
    (initial : Config) (before : Mem) (first : Watch) : Prop :=
  ∀ {c u view}, Logged p g worker initial before first c u view →
    c.live.fid = 6 → Raw.Full.Goal.Quiet c.live.stack

def Finished (p : Schema.Program) (g : Func) (worker : Raw.Budget)
    (initial : Config) (before : Mem) (first : Watch) (x : Context) (answer : Calls.State)
    (c : Config) (m : Mem) :=
  ∃ tick view, x.offset < tick ∧ tick ≤ worker.steps ∧
    let d : Config := ⟨x.caller,x.below,tick⟩
    Logged p g worker initial before first d (back x answer) view ∧
    Credit p worker d view ∧ Passage p g worker c m d (back x answer)

theorem event (observe : Samples p g worker initial before first)
    (past : Logged p g worker initial before first c m view)
    (paid : Credit p worker c view)
    (ready : alignedService p g worker c m = true) (actor : c.live.fid = 6)
    (hit : effectAt machine eng p g m c.live.stack = .ok ⟨u,a,none⟩)
    (go : (Raw.step machine p worker a c).status = .running)
    (same : (Raw.step machine p worker a c).state = d) :
    ∃ next, Logged p g worker initial before first d u next ∧
      Credit p worker d next ∧ Passage p g worker c m d u := by
  obtain ⟨next,seen⟩ := observe past actor hit
  have shorter := Raw.decreases machine p worker a c (by rw [go];rfl)
  rw [same] at shorter
  refine ⟨next,.extend past actor hit go same seen,paid.advance hit go same seen,1,?_,by omega⟩
  obtain ⟨_,_,credit⟩ := paid
  have room := Raw.EchoBudget.notSpent credit
  constructor
  · intro fuel z s ran
    unfold alignedService at ready
    rw [Nat.add_comm,run]
    simp only [ready,room,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
      pure,Option.bind_some,hit,go,same,ran]
  intro fuel turn
  rw [Nat.add_comm,find]
  simp only [room,Bool.not_false,guard,ite_true,Option.bind_eq_bind,pure,Option.bind_some,
    actor,show (6 == (7 : Nat)) = false by decide,Bool.false_eq_true,if_false,hit,go,same]

theorem clockBound (paid : Credit p worker c view) : c.ticks ≤ worker.steps := by
  obtain ⟨_,_,_,_,_,_,_,time,_⟩ := paid
  simp only [erase] at time
  omega

#print axioms event
#print axioms clockBound
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
