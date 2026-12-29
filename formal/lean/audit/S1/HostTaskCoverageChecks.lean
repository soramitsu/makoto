import HostTaskCoverage

/-! Use the same generated ordinary obligations before a checkpoint
    or a ranked scheduler. A total return judgment cannot use the
    checkpoint-only alternative or a reported resource limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual boot)
open Tasks.Selection.Terminal.Search
variable [Meaning] {input : HostReserve.VC.Input} {a : HostBox.Request obs} {limit : Bool}
    {rest : Driver obs} {out : Dispatch.Result obs} {c : Raw.Config Raw.Window} {t : Store}

structure Prefix (p : Schema.Program) (input : HostReserve.VC.Input) (f : Func)
    (rest : Driver obs) (answers : Bounded.Responses obs)
    (test : Raw.Full.Value → Bool) (cut : Pool obs → Bool) (n : Nat) : Prop where
  start : ∃ c t, Initial p input f c t ∧
    generate p f obs input.budget true (post p input f)
      (Service.resume p input rest answers test cut n) input.fuel c (boot input f t)
  coverage : ∀ o, Exact (machine p input.budget o rest) answers
  again : ∀ o, Renew.Closed (machine p input.budget o rest) answers test cut
  result : ∀ v, test v = true → ∀ store, Promises p f input.args store v

def Check (p : Schema.Program) (input : HostReserve.VC.Input)
    (f : Func) (rest : Driver obs) (limit : Bool) :=
  Ordinary p input f obs limit ∨
    (limit = true ∧ ∃ answers test cut n, Prefix p input f rest answers test cut n) ∨
    stratified p = true ∧ ∃ inv tags,
      Goals p input f false inv rest tags ∧ Follows p input.budget inv rest

theorem segments {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}
    {cut : Pool obs → Bool} (dec : Raw.decodeAll bs = some p)
    (proof : Prefix p input f rest answers test cut n) : Valid bs p input f rest true := by
  obtain ⟨c,t,init,gen⟩ := proof.start
  refine ⟨c,t,init,?_⟩
  intro o rs
  have accepted := (entry init dec).mp gen o rs
  dsimp only
  cases eq : Dispatch.read bs (actual input o rs) with
  | ordinary answer =>
    rw [eq] at accepted
    cases answer with
    | rejected => exact accepted
    | success => exact ⟨⟨restored init dec eq,accepted⟩,by simp⟩
  | handoff q =>
    rw [eq] at accepted
    simp only [Dispatch.read,EchoLock.decodeExact,dec] at eq
    obtain ⟨g,z,u,h⟩ := Dispatch.handoff.mp eq
    cases Option.some.inj (h.function.symm.trans init.slot)
    exact ⟨⟨z,u,h,h.owners,h.issued.2.1,fun _ path =>
      Service.safe h (proof.coverage o) (proof.again o) (Service.initial h accepted)
        proof.result path⟩,by simp⟩

theorem completed {rates : Nat → Nat} (proof : Complete p a f rest rates out) :
    Result p a f rest limit out := by
  have ok := ContractMode.preserves proof
  cases out with
  | ordinary ans =>
    cases ans with
    | rejected => exact False.elim proof
    | success => exact ⟨ok,fun _ => ⟨_,proof⟩⟩
  | handoff => exact ⟨ok,fun _ => ⟨_,proof⟩⟩

theorem sound (dec : Raw.decodeAll bs = some p) (proof : Check p input f rest limit) :
    Valid bs p input f rest limit := by
  rcases proof with basic|⟨rfl,_,_,_,_,seg⟩|⟨graph,inv,tags,goals,steps⟩
  · exact ordinary dec basic
  · exact segments dec seg
  have read : checkStrata bs = some p := by simp [checkStrata,EchoLock.decodeExact,dec,graph,guard]
  obtain ⟨c,t,init,_⟩ := goals.booted
  have done := (Follows.fromBytes (p := p) (input := input) (rest := rest)
    (f := f) steps read goals).2
  exact ⟨c,t,init,fun o rs => completed (rates := fun _ => allowance input.budget (tier p input.fid + 1))
    (a := actual input o rs) (out := Dispatch.read bs (actual input o rs)) (done o rs)⟩

#print axioms segments
#print axioms completed
#print axioms sound
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
