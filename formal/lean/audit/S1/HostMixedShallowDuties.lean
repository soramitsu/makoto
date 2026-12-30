import HostMixedShallowSix

/-! Retain the original depth-two frame test for the ordinary
    prefix. Each admitted handoff needs the parent schedule only
    on two grants, just as for the larger caller depths. -/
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

def tasks (p : Schema.Program) (req service : HostBox.Request emptyObs) (d : Mutex.Machine) : Prop :=
  ∀ r, Ran p (tall req) r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p (tall req) r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps → permits p req r x q y = true →
        ∀ j, make p req.budget (startNode req r x q addr y) = some j →
          Counter.Both.required req service (machine p req.budget req.oracle d)
            (startNode req r x q addr y) j (code r x q)

theorem resumes (h : Context p (tall req) r x q addr cap) (ok : Counter.checked p = true)
    (id : req.fid = 10) (two : req.budget.depth = 2) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (mk : make p req.budget (startNode req r x q addr y) = some j)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let d := serving p service level minimum slice worker mode
    let a := startNode req r x q addr y
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running (FirstWrap.resume p req a j)) ↔
      Counter.Both.required req service m a j (code r x q) := by
  intro d a m
  have valid := (FirstWrap.sites h (Counter.Both.options ok)).1
  have initial := (after id mk d).trans (Wrap.advance h valid id two filled mk d)
  exact initial.symm.trans (reduced h ok id two filled time mk wide depth)

theorem tasksIff (ok : Counter.checked p = true) (id : req.fid = 10)
    (two : req.budget.depth = 2) (wide : 3 ≤ slice)
    (depth : req.budget.depth = service.budget.depth) :
    let d := serving p service level minimum slice worker mode
    Wrap.tasks p req d ↔ tasks p req service d := by
  intro d
  rw [Wrap.tasks,if_pos two]
  constructor
  · intro safe r run x parsed q addr cap h yes y filled fuel time frames j mk
    exact (resumes (mode := mode) (level := level) (minimum := minimum) (worker := worker)
      h ok id two filled time mk wide depth).mp
        (safe r run x parsed q addr cap h yes y filled fuel time frames j mk)
  intro safe r run x parsed q addr cap h yes y filled fuel time frames j mk
  exact (resumes h ok id two filled time mk wide depth).mpr
    (safe r run x parsed q addr cap h yes y filled fuel time frames j mk)

#print axioms resumes
#print axioms tasksIff
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
