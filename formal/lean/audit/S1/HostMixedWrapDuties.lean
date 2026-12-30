import HostMixedWrapClock
import HostMixedShallowWrapReady

/-! Keep the original table duty for a short caller. Otherwise a
    renewable grant leaves exactly one duty at the second allocation.
    The matching refusal has already returned without a fault. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {mode : OptionStep.Mode} {p : Schema.Program}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}

    {minimum slice level : Nat} {worker : Raw.Budget} {service : HostBox.Request emptyObs}

def pending (p : Schema.Program) (req : HostBox.Request emptyObs) (d : Mutex.Machine)
    (a : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) : Prop :=
  let m := machine p req.budget req.oracle d
  let t := resume p req a j
  if a.ctrl.ticks+1 < req.budget.steps then
    req.oracle req.next = true → Offset.Alone.Safe m (.running
      (t.resume 1 10 (yes body (a.ctrl.ticks+2) (publishedAt p req a j))))
  else Offset.Alone.Safe m (.running t)

theorem reduce (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) (wide : 3 ≤ slice) :
    let a := node req r x q addr y
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running (resume p req a j)) ↔ pending p req d a j (code r x q) := by
  intro a d m
  unfold pending
  dsimp only
  split
  next room =>
    have before := (after id mk d).trans (advance h (sites h ok).1 id filled time mk d)
    exact before.symm.trans (scheduled h ok id filled room mk wide)
  exact Iff.rfl

def duties (p : Schema.Program) (req : HostBox.Request emptyObs) (d : Mutex.Machine) : Prop :=
  ∀ r, Ran p req r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p req r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps →
        ∀ j, make p req.budget (node req r x q addr y) = some j →
          pending p req d (node req r x q addr y) j (code r x q)

theorem dutiesIff (ok : acceptsOption p = true) (id : req.fid = 10)
    (deep : 3 ≤ req.budget.depth) (wide : 3 ≤ slice) :
    let d := serving p service level minimum slice worker mode
    Shallow.Wrap.tasks p req d ↔ duties p req d := by
  intro d
  rw [Shallow.Wrap.tasks,if_neg (show req.budget.depth ≠ 2 by omega)]
  constructor
  · intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
    exact (reduce (service := service) (mode := mode) (level := level) (worker := worker) (minimum := minimum)
      h ok id fill time mk wide).mp (safe r ran x parsed q addr cap h pos y fill fuel time j mk)
  intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
  exact (reduce h ok id fill time mk wide).mpr (safe r ran x parsed q addr cap h pos y fill fuel time j mk)

#print axioms reduce
#print axioms dutiesIff
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
