import HostSettlementPrice

/-! Put the ownership test in the continuation of the ordinary goal
    generator. Its inputs are exactly the control and snapshot left at
    handoff. Evidence can depend on the remaining tape and oracle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {bs : List UInt8} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {c : Raw.Config Raw.Window} {t : Store}
    {a : HostBox.Request obs} {o : Heap.Oracle} {rs : Machine.Tape obs} {q : Node obs}
    {rest : Driver obs} {rates : Nat → Nat} {limit : Bool} {n : Nat}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value} {heap : SharedHeap.State}
    {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}

def readyAt (p : Schema.Program) (input : HostReserve.VC.Input) (rest : Driver obs)
    (test : Raw.Full.Value → Bool) (o : Heap.Oracle) (q : Node obs) :=
  ∃ answers policy heap n, Exact (machine p input.budget o rest) answers ∧
    SharedHeap.Good heap ∧
    Sweep.check (machine p input.budget o rest) answers policy o test n
      (Tasks.initial input.fid q) heap = true

def resume (p : Schema.Program) (input : HostReserve.VC.Input) (rest : Driver obs)
    (test : Raw.Full.Value → Bool) : Dispatch.Rules.Continue :=
  fun z u => ∀ oracle, ∀ tape : Machine.Tape obs,
    readyAt p input rest test oracle ⟨z,attach u tape,fun _ => none⟩

theorem initial (h : Opening p (actual input o rs) q f c t)
    (ready : resume p input rest test q.ctrl (snapshot q.data)) :
    readyAt p input rest test o q := by
  have run := ready o q.data.host.tape
  have same : (⟨q.ctrl,attach (snapshot q.data) q.data.host.tape,fun _ => none⟩ : Node obs) = q := by
    rw [← funext h.arrived.1.blank]
    rfl
  rw [same] at run
  exact run

variable [Meaning]

def Verified (p : Schema.Program) (input : HostReserve.VC.Input) (rest : Driver obs)
    (test : Raw.Full.Value → Bool) (o : Heap.Oracle) (q : Node obs) :=
  ∃ policy heap n,
    Sweep.Safe (machine p input.budget o rest) policy o test n input.fid q heap

theorem resumed (h : Opening p (actual input o rs) q f c t)
    (ready : resume p input rest test q.ctrl (snapshot q.data))
    (exit : ∀ v, test v = true → ∀ store, Promises p f input.args store v) :
    Result p (actual input o rs) f rest limit (.handoff q) ∧
      Verified p input rest test o q := by
  obtain ⟨answers,policy,heap,n,exact,good,ran⟩ := initial h ready
  obtain ⟨out,safe⟩ := settled (limit := limit) (rates := fun _ => n) (test := test)
    (policy := policy) (heap := heap) (n := n) h exit exact good ran (allowance h n)
  exact ⟨out,policy,heap,n,safe⟩

structure Goal (p : Schema.Program) (input : HostReserve.VC.Input)
    (f : Func) (rest : Driver obs) (limit : Bool) (test : Raw.Full.Value → Bool) : Prop where
  start : ∃ c t, Initial p input f c t ∧
    generate p f obs input.budget limit (post p input f) (resume p input rest test)
      input.fuel c (boot input f t)
  exit : ∀ v, test v = true → ∀ store, Promises p f input.args store v

theorem sound (dec : Raw.decodeAll bs = some p)
    (goal : Goal p input f rest limit test) :
    Valid bs p input f rest limit ∧
    ∀ o, ∀ rs : Machine.Tape obs, ∀ q,
      Dispatch.read bs (actual input o rs) = .handoff q → Verified p input rest test o q := by
  obtain ⟨c,t,init,gen⟩ := goal.start
  have atTask : ∀ o, ∀ rs : Machine.Tape obs, ∀ q, Dispatch.read bs (actual input o rs) = .handoff q →
      Result p (actual input o rs) f rest limit (.handoff q) ∧ Verified p input rest test o q := by
    intro o rs q eq
    have good := (entry init dec).mp gen o rs
    rw [eq] at good
    simp only [Dispatch.read,EchoLock.decodeExact,dec] at eq
    obtain ⟨g,z,u,h⟩ := Dispatch.handoff.mp eq
    cases Option.some.inj (h.function.symm.trans init.slot)
    exact resumed h good goal.exit
  refine ⟨⟨c,t,init,?_⟩,fun o rs q h => (atTask o rs q h).2⟩
  intro o rs
  have good := (entry init dec).mp gen o rs
  dsimp only
  cases eq : Dispatch.read bs (actual input o rs) with
  | handoff q => exact (atTask o rs q eq).1
  | ordinary answer =>
    rw [eq] at good
    cases answer with
    | rejected => exact good
    | success =>
      have done := restored init dec eq
      exact ⟨⟨done,good⟩,fun _ => ⟨fun _ => 0,done,good⟩⟩

#print axioms initial
#print axioms resumed
#print axioms sound
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
