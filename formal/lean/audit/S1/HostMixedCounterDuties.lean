import HostMixedCounterBoth

/-! Apply the full allocation rule at every successful handoff.
    Zero or one remaining publication tick needs no special duty. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Both
open FirstWrap.Counter
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {mode : OptionStep.Mode} {p : Schema.Program}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}

    {minimum slice level : Nat} {worker : Raw.Budget} {service : HostBox.Request emptyObs}
    {g w : Schema.Func} {b : Raw.Budget} {o : Heap.Oracle}

theorem options (ok : Counter.checked p = true) : acceptsOption p = true := by
  simp only [Counter.checked,Bool.and_eq_true] at ok
  exact ok.1.1.1.1

theorem reduces (h : Context p req r x q addr cap) (ok : Counter.checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let a := node req r x q addr y
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    FirstWrap.pending p req d a j (code r x q) ↔
      required req service m a j (code r x q) := by
  intro a d m
  have opts := options ok
  have init := (after id mk d).trans (FirstWrap.advance h (sites h opts).1 id filled time mk d)
  have second := FirstWrap.reduce (minimum := minimum) (worker := worker) (mode := mode) (level := level)
    (service := service) h opts id filled time mk wide
  exact (init.trans second).symm.trans (schedule h ok id filled time mk wide depth)

def tasks (p : Schema.Program) (req service : HostBox.Request emptyObs) (d : Mutex.Machine) : Prop :=
  ∀ r, Ran p req r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p req r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps →
        ∀ j, make p req.budget (node req r x q addr y) = some j →
          required req service (machine p req.budget req.oracle d) (node req r x q addr y) j (code r x q)

theorem tasksIff (ok : Counter.checked p = true) (id : req.fid = 10) (wide : 3 ≤ slice)
    (depth : req.budget.depth = service.budget.depth) :
    let d := serving p service level minimum slice worker mode
    FirstWrap.duties p req d ↔ tasks p req service d := by
  intro d
  constructor
  · intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
    exact (reduces (mode := mode) (level := level) (worker := worker) (minimum := minimum)
      h ok id fill time mk wide depth).mp (safe r ran x parsed q addr cap h pos y fill fuel time j mk)
  intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
  exact (reduces h ok id fill time mk wide depth).mpr (safe r ran x parsed q addr cap h pos y fill fuel time j mk)

#print axioms options
#print axioms reduces
#print axioms tasksIff
end Reader.Limit.Decision.FirstWrap.Counter.Both
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
