import HostMixedShallowCapacity

/-! Pay the first positive-capacity step from the installed
    allowance. Reduce both paths to the checked reply endpoints
    on the caller's actual two-frame parent table. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}
open FirstWrap.Counter
open FirstWrap.Counter.Capacity
open Listener.Configured (install openAt)
variable {m : Mutex.Machine}

theorem route (h : Context p (tall req) r x q addr cap) (ok : Capacity.ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (two : req.budget.depth = 2)
    (mk : make p req.budget (startNode req r x q addr y) = some j)
    (lower : Minimum.checked p = true) (wide : 7 ≤ slice) :
    let v := startNode req r x q addr y
    let d := machine p req.budget req.oracle (install p level minimum slice worker m)
    Both.required req service d v j (code r x q) ↔
      Response.required p req service level minimum slice worker m v j (code r x q) cap := by
  intro v d
  let body := code r x q
  let a := parentAt v j body
  obtain ⟨l,loop,_,seen⟩ := enter h ok listener filled two mk level
  have only : Only (Counter.launch v j body) a := alone _
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks+10
    have paid := Minimum.bound h lower filled
    omega
  have paid : a.ctrl.ticks+7 ≤ Listener.allowance minimum slice a :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  unfold Both.required Response.required
  rw [loop]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  refine (seen.turn (minimum := minimum) (slice := slice) (m := m) only).trans ?_
  unfold Capacity.remaining
  by_cases off : cap = 0
  · have miss : openAt p level a = none := seen.first.trans (if_neg (fun h => h.2 off))
    rw [if_neg (fun h => h.2 off),if_pos off]
    exact Response.readyRead seen.test miss late only
  rw [if_pos ⟨late,off⟩,if_neg off,and_iff_right paid]
  have after : 38 ≤ (headerAt a body l a.ctrl.ticks cap).ctrl.ticks := by
    change 38 ≤ a.ctrl.ticks + Capacity.cost cap + 3
    omega
  exact Response.readyRead seen.header seen.next after (only.resume _)

def arrivals (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine) : Prop :=
  ∀ r, Ran p (tall req) r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p (tall req) r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + Decision.cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps → permits p req r x q y = true →
        ∀ j, make p req.budget (startNode req r x q addr y) = some j →
          Response.required p req service level minimum slice worker m
            (startNode req r x q addr y) j (code r x q) cap

theorem arrivalsIff (ok : Capacity.ready p = true) (lower : Minimum.checked p = true)
    (two : req.budget.depth = 2) (wide : 7 ≤ slice) :
    Choice.tasks p req service (install p level minimum slice worker m) ↔
      arrivals p req service level minimum slice worker m := by
  constructor
  · intro safe r ran x parsed q addr cap h pos y fill fuel time frames j mk
    exact (route (level := level) (minimum := minimum) (worker := worker) (m := m)
      h ok pos fill two mk lower wide).mp
        (safe r ran x parsed q addr cap h pos y fill fuel time frames j mk)
  intro safe r ran x parsed q addr cap h pos y fill fuel time frames j mk
  exact (route h ok pos fill two mk lower wide).mpr
    (safe r ran x parsed q addr cap h pos y fill fuel time frames j mk)

#print axioms route
#print axioms arrivalsIff
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
