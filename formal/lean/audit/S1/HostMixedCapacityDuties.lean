import HostMixedCapacityTurn

/-! Connect the two-grant residual directly to the configured
    service. Keep only the safety duty after each accepted read
    and the underlying action on a miss. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

variable {service : HostBox.Request emptyObs}

def required (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine)
    (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) (cap : Nat) : Prop :=
  let d := machine p req.budget req.oracle (install p level minimum slice worker m)
  let a := parentAt v j body
  Both.allows req service v.ctrl.ticks 1 0 = true →
    Both.allows req service v.ctrl.ticks 6 1 = true →
      match Raw.Retry.listener body with
      | none => False
      | some l =>
        remaining p level minimum slice m d (launch v j body) a
          (headerAt a body l a.ctrl.ticks cap) cap

theorem reduces (h : Context p req r x q addr cap) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j) :
    let v := node req r x q addr y
    let d := machine p req.budget req.oracle (install p level minimum slice worker m)
    Both.required req service d v j (code r x q) ↔
      required p req service level minimum slice worker m v j (code r x q) cap := by
  intro v d
  obtain ⟨l,loop,_,_,seen⟩ := enterAt h ok listener filled mk level
  have one : Only (launch v j (code r x q)) (parentAt v j (code r x q)) := alone _
  unfold Both.required required
  rw [loop]
  exact forall_congr' fun _ => forall_congr' fun _ => seen.turn one

def tasks (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine) : Prop :=
  ∀ r, Ran p req r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p req r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + Decision.cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps →
        ∀ j, make p req.budget (node req r x q addr y) = some j →
          required p req service level minimum slice worker m
            (node req r x q addr y) j (code r x q) cap

theorem tasksIff (ok : ready p = true) :
    Both.tasks p req service (install p level minimum slice worker m) ↔
      tasks p req service level minimum slice worker m := by
  constructor
  · intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
    exact (reduces (level := level) (worker := worker) (minimum := minimum)
      (slice := slice) h ok pos fill mk).mp (safe r ran x parsed q addr cap h pos y fill fuel time j mk)
  intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
  exact (reduces h ok pos fill mk).mpr (safe r ran x parsed q addr cap h pos y fill fuel time j mk)

#print axioms reduces
#print axioms tasksIff
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
