import HostTaskRenew

/-! For an entry explicitly marked as possibly diverging, generate
    an ordinary return goal or a scheduler checkpoint goal. Discharge
    neither a fault nor a missing response by using the divergence flag. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Service
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
variable {input : HostReserve.VC.Input} {answers : Bounded.Responses obs}
    {o : Heap.Oracle} {rs : Machine.Tape obs}
    {req : HostBox.Request obs} {q : Node obs}
    {c : Raw.Config Raw.Window} {t : Store} {rest : Driver obs}
    {test : Raw.Full.Value → Bool} {x : Phase obs} {cut : Pool obs → Bool}

variable [Meaning]

structure AllGoals (p : Schema.Program) (input : HostReserve.VC.Input) (f : Func)
    (rest : Driver obs) (answers : Bounded.Responses obs)
    (test : Raw.Full.Value → Bool) (cut : Pool obs → Bool) (n : Nat) : Prop where
  mode : f.mayDiverge = true
  requires : Static.Admissible p f input.args ∧ Requires p f input.args
  start : ∃ c t, Dispatch.Rules.Initial p input f c t ∧
    Dispatch.Rules.generate p f obs input.budget false (Dispatch.Rules.post p input f)
      (resume p input rest answers test cut n) input.fuel c (boot input f t)
  coverage : ∀ o, Exact (machine p input.budget o rest) answers
  again : ∀ o, Renew.Closed (machine p input.budget o rest) answers test cut
  result : ∀ v, test v = true → ∀ store, Promises p f input.args store v

def Correct (p : Schema.Program) (a : HostBox.Request obs) (f : Func) (rest : Driver obs) :
    Dispatch.Result obs → Prop
  | .ordinary (.rejected ..) => False
  | .ordinary (.success answer) => Dispatch.Rules.Restored p f a answer ∧
      Promises p f a.args answer.memory.host.calls.live.store answer.value
  | .handoff q => ∃ c t, Opening p a q f c t ∧ Inventory a f t q.data ∧
      0 < q.data.stock.length ∧ ∀ x, Reach p f a rest (origin a f c t) x → Post p f a rest x

theorem allInputs (dec : Raw.decodeAll bs = some p)
    (ok : AllGoals p input f rest answers test cut n) :
    p.fns[input.fid]? = some f ∧ f.mayDiverge = true ∧
    Static.Admissible p f input.args ∧ Requires p f input.args ∧
    ∀ o, ∀ tape : Machine.Tape obs,
      let req := actual input o tape
      Correct p req f rest (Dispatch.read bs req) := by
  obtain ⟨c,t,init,gen⟩ := ok.start
  refine ⟨init.slot,ok.mode,ok.requires.1,ok.requires.2,?_⟩
  intro oracle tape
  have accepted := (Dispatch.Rules.entry init dec).mp gen oracle tape
  dsimp only
  cases eq : Dispatch.read bs (actual input oracle tape) with
  | ordinary answer =>
    rw [eq] at accepted
    cases answer with
    | rejected => exact Bool.false_ne_true accepted.2
    | success => exact ⟨Dispatch.Rules.restored init dec eq,accepted⟩
  | handoff r =>
    rw [eq] at accepted
    simp only [Dispatch.read,EchoLock.decodeExact,dec] at eq
    obtain ⟨g,z,u,h⟩ := Dispatch.handoff.mp eq
    cases Option.some.inj (h.function.symm.trans init.slot)
    exact ⟨z,u,h,h.owners,h.issued.2.1,fun _ path =>
      safe h (ok.coverage oracle) (ok.again oracle) (initial h accepted) ok.result path⟩

#print axioms allInputs
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Service
