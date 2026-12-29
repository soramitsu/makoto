import HostCellEntryCompletion

/-! A mixed-mode total correctness rule. There is no allowed resource
    refusal. Every scheduler prefix is bounded, has a continuation to
    a return and satisfies the combined progress and postcondition rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Dispatch
namespace Rules

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

variable {rates : Nat → Nat}

open Tasks.Bound (spends ranked finishes)

open Mutex.Accept.Joined (Path prepend)
open Tasks.Bound (remaining initialCost decreases)

variable [Meaning] {x y : Phase obs}

def Complete (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (rest : Driver obs) (rates : Nat → Nat) : Result obs → Prop
  | .ordinary (.rejected ..) => False
  | .ordinary (.success answer) => Restored p f a answer ∧
      Promises p f a.args answer.memory.host.calls.live.store answer.value
  | .handoff q => ∃ c t, Opening p a q f c t ∧ Inventory a f t q.data ∧
      ∀ k y, Path (Step p f a rest) (origin a f c t) k y →
        k ≤ a.fuel + price a.budget rates q ∧ Entry.Post p f a rest y ∧
        ∃ j v, k + j ≤ a.fuel + price a.budget rates q ∧
          Path (Step p f a rest) y j (.jobs (.exit v)) ∧
          ∀ store, Promises p f a.args store v

theorem total (dec : Raw.decodeAll bs = some p)
    (checked : Goals p input f false inv rest tags)
    (cost : Remaining p input.budget inv rest rates) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ o, ∀ rs : Machine.Tape obs,
      let req := actual input o rs
      Complete p req f rest rates (read bs req) := by
  obtain ⟨unique,each⟩ := mixed dec checked
  refine ⟨unique,?_⟩
  intro o rs
  have safe := each o rs
  dsimp only at safe ⊢
  cases eq : read bs (actual input o rs) with
  | ordinary out =>
    rw [eq] at safe
    cases out with
    | rejected => exact Bool.false_ne_true safe.2
    | success => exact safe
  | handoff q =>
    rw [eq] at safe
    obtain ⟨c,t,h,owners,_,tasks,post⟩ := safe
    have cheap : Downs p (actual input o rs) inv rest rates :=
      rankedCalls checked.localSteps cost
    refine ⟨c,t,h,owners,?_⟩
    intro k y run
    obtain ⟨reach,le⟩ := residual h tasks cheap run
    obtain ⟨j,v,bound,path,good⟩ := completion h tasks cheap reach (Nat.le_refl _)
    exact ⟨by omega,post y reach,j,v,by omega,path,good⟩

#print axioms total

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
