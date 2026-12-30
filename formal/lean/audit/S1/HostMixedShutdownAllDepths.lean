import HostMixedShutdownReaders

/-! Move each launch reply through the next parent dispatch.
    Only the two-frame reader needs the rechecked frame guard. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
variable {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {y : Trial emptyObs} {j : Constructor.Request}

open Shallow (tall startNode permits)

def LaterDuties (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  let small := req.budget.depth = 2
  let input := if small then tall req else req
  let base := Clock.renew p service minimum slice worker
  ∀ r, Ran p input r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p input r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + Decision.cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps → (small → Shallow.permits p req r x q y = true) →
        let v := if small then startNode req r x q addr y else node req r x q addr y
        ∀ j, make p req.budget v = some j →
          subsequent p r.parent req service level minimum slice worker base v j
            (code r x q) (descriptor x addr) cap

theorem throughParent (ok : ready p = true) (lower : Minimum.checked p = true)
    (checks : check p = true) (extra : suffix p = true)
    (calls : supports p = true) (close : closing p = true) (finish : Shutdown.Source.check p = true)
    (space : 0 < worker.steps ∧ 1 < worker.depth) (wide : 19 ≤ slice) :
    Duties p req service level minimum slice worker ↔
    LaterDuties p req service level minimum slice worker := by
  have add : (Clock.renew p service minimum slice worker).wrap 3 = AtomicWords.add := rfl
  unfold Duties LaterDuties
  refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun x =>
    forall_congr' fun _ => forall_congr' fun q => forall_congr' fun addr =>
    forall_congr' fun cap => forall_congr' fun h => forall_congr' fun pos =>
    forall_congr' fun y => forall_congr' fun filled => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun j => forall_congr' fun mk => ?_
  by_cases two : req.budget.depth = 2
  · simp only [if_pos two] at h mk ⊢
    rw [Shallow.same two] at mk
    exact bothReaders h ok lower checks extra calls close finish space add pos filled mk wide
      rfl rfl rfl
  simp only [if_neg two] at h mk ⊢
  exact bothReaders h ok lower checks extra calls close finish space add pos filled mk wide
    rfl rfl rfl

#print axioms throughParent
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
