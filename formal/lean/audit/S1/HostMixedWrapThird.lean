import HostMixedWrapSwitch

/-! At the only runnable task, a driver selecting the checked option
    operation has no remaining work on refusal. On a grant the only
    safety obligation starts at the counter constructor. -/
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

def action (p : Schema.Program) (b : Raw.Budget) (u : Node obs) : Action obs :=
  match unwrap p b u .mutex with
  | some (v,none) => .next v
  | some (_,some val) => .ret val
  | none => .fault .invalid

theorem third {a : Node obs} {d : Driver obs}
    (id : req.fid = 10)
    (mk : make p req.budget a = some j)
    (wrap : wrapper p req.budget (registered p req.budget a j 1) = some Constructor.Echo.mu) :
    let m := machine p req.budget req.oracle d
    let u := publishedAt p req a j
    let t := Constructor.second p req.budget a j (freshTable a) 1 10 Constructor.Echo.mu req.oracle
    Runtime p req d (.handoff a) ↔
      Offset.Alone.Duties m (Offset.Alone.run m 1 t u) := by
  let m := machine p req.budget req.oracle d
  let v := registered p req.budget a j 1
  have first : m.dispatch a = .newCell j.cell (registered p req.budget a j) := by
    simp [m,machine,driver,mk]
  have again : m.dispatch v = .next (publishedAt p req a j) := by
    simp [m,machine,driver,v,exclusive (Constructor.verified wrap),Constructor.fallback,wrap,publishedAt]
  refine (Offset.Alone.entry (p := p) (q := a) id d 3).trans ?_
  change Offset.Alone.Duties m (Offset.Alone.start m a 3) ↔ _
  rw [Offset.Alone.start,Offset.Alone.run,first]
  change Offset.Alone.Duties m (Offset.Alone.run m 2 (table p req.budget a j) v) ↔ _
  rw [Offset.Alone.run,again]
  rfl

theorem remaining {b : Raw.Budget} (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (id : req.fid = 10) (filled : Filled p r x y) (d : Driver obs)
    (room : (position r x q y).ticks+1 < req.budget.steps)
    (paid : (position r x q y).ticks+2+(if req.oracle req.next then 3 else 2) ≤
      b.steps) :
    let a := node req r x q addr y
    let n := a.ctrl.ticks+2
    let m := machine p req.budget req.oracle d
    ∀ j, make p req.budget a = some j →
      let u := publishedAt p req a j
      m.dispatch u = action p b u →
        (Runtime p req d (.handoff a) ↔
          (req.oracle req.next = true → Offset.Alone.Safe m (.running
            ((resume p req a j).resume 1 10 (yes (code r x q) n u))))) := by
  intro a n m j mk u take
  have time : a.ctrl.ticks+1 < req.budget.steps := room
  obtain ⟨_,seen,_,_,branch⟩ := switched h ok filled d room paid
  cases Option.some.inj (seen.symm.trans mk)
  obtain ⟨_,made,which,cell⟩ := Decision.made h (shape h (sites h ok).1).1 filled
    (by change a.ctrl.ticks < req.budget.steps;omega)
  cases Option.some.inj (made.symm.trans seen)
  have wrap := packed h (sites h ok).1 made which cell time
  have selected := third (d := d) id made wrap
  rw [resume,if_pos time]
  apply selected.trans
  change Offset.Alone.Duties m (Offset.Alone.run m 1 _ u) ↔ _
  rw [Offset.Alone.run,take,action]
  split at branch
  next grant =>
    rw [branch.1,imp_iff_right grant]
    rfl
  next deny =>
    obtain ⟨v,no,_⟩ := branch
    rw [no]
    exact ⟨fun _ yes => False.elim (deny yes),fun _ => Offset.Alone.exitSafe⟩

#print axioms third
#print axioms remaining
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
