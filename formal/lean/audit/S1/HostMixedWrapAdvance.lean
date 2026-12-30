import HostMixedWrapResult
import HostMixedListenCases

/-! Reduce safety to the state after both forced scheduler steps.
    An allowance exhausted by the constructor keeps the original
    one-step obligation. No favorable oracle answer is assumed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap
open Offset.Alone
variable {p : Schema.Program} {obs : Machine.Obs} {g : Schema.Func}
    {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs} {j : Constructor.Request}

def resume (p : Schema.Program) (req : HostBox.Request obs) (a : Node obs)
    (j : Constructor.Request) :=
  if a.ctrl.ticks+1 < req.budget.steps then
    Constructor.second p req.budget a j (freshTable a) 1 10 Constructor.Echo.mu req.oracle
  else table p req.budget a j

theorem paid {a : Node obs} (id : req.fid = 10)
    (mk : make p req.budget a = some j)
    (wrap : wrapper p req.budget (registered p req.budget a j 1) = some Constructor.Echo.mu)
    (d : Driver obs) :
    Runtime p req d (.handoff a) ↔
      Offset.Alone.Safe (machine p req.budget req.oracle d) (.running (Constructor.second p req.budget
        a j (freshTable a) 1 10 Constructor.Echo.mu req.oracle)) := by
  let m := machine p req.budget req.oracle d
  let u := registered p req.budget a j 1
  have first : m.dispatch a = .newCell j.cell (registered p req.budget a j) := by
    simp [m,machine,driver,mk]
  have again : m.dispatch u = .next (Constructor.result p req.budget u Constructor.Echo.mu
      req.oracle) := by
    simp [m,machine,driver,u,exclusive (Constructor.verified wrap),Constructor.fallback,wrap]
  refine (Offset.Alone.entry (p := p) (q := a) id d 2).trans ?_
  change Offset.Alone.Duties m (Offset.Alone.start m a 2) ↔ _
  rw [Offset.Alone.start,Offset.Alone.run,first]
  change Offset.Alone.Duties m (Offset.Alone.run m 1 (table p req.budget a j) u) ↔ _
  rw [Offset.Alone.run,again]
  rfl

theorem advance (h : Context p req r x q addr cap) (ok : checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) (d : Driver obs) :
    let a := node req r x q addr y
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running (table p req.budget a j)) ↔ Offset.Alone.Safe m (.running (resume p req a j)) := by
  dsimp only
  unfold resume
  split
  next room =>
    obtain ⟨j',seen,which,cell⟩ := made h (shape h ok).1 filled time
    cases Option.some.inj (seen.symm.trans mk)
    exact (after id seen d).symm.trans (paid id seen (packed h ok seen which cell room) d)
  exact Iff.rfl

def jobs (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs)
    (r : Sample obs) (x : Second obs) : Prop :=
  ∀ q addr cap, Context p req r x q addr cap → 0 ≤ descriptor x addr →
    ∀ y, Filled p r x y → Limit.cost r x + cost y < req.fuel →
      (position r x q y).ticks < req.budget.steps →
      ∀ j, make p req.budget (node req r x q addr y) = some j →
        Offset.Alone.Safe (machine p req.budget req.oracle d)
          (.running (resume p req (node req r x q addr y) j))

theorem jobsIff (ok : checked p = true) (id : req.fid = 10) (d : Driver obs) :
    Decision.jobs p req d r x ↔ jobs p req d r x := by
  constructor
  · intro safe q addr cap h pos y fill fuel time j mk
    exact (advance h ok id fill time mk d).mp (safe q addr cap h pos y fill fuel time j mk)
  intro safe q addr cap h pos y fill fuel time j mk
  exact (advance h ok id fill time mk d).mpr (safe q addr cap h pos y fill fuel time j mk)

#print axioms paid
#print axioms advance
#print axioms jobsIff
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
