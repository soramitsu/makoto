import HostMixedWrapThird
import HostCellOptionClock

/-! Execute the forced third turn with the renewable listener driver.
    Only the constructor and its publication need caller ticks. The
    service slice covers the following switch, even on clock equality. -/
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

abbrev serving (p : Schema.Program) (service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (mode : OptionStep.Mode := .recorded) :=
  OptionStep.route p level minimum slice worker (Clock.renew p service minimum slice worker) mode

theorem active (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (room : (position r x q y).ticks+1 < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) :
    OptionStep.Present (publishedAt p req (node req r x q addr y) j) .mutex := by
  obtain ⟨_,found,which,_⟩ := Decision.made h (shape h (sites h ok).1).1 filled (by omega)
  cases Option.some.inj (found.symm.trans mk)
  simp only [OptionStep.Present,publishedAt,Constructor.result,published,registered,which]
  exact ⟨rfl,rfl⟩

theorem scheduled (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (room : (position r x q y).ticks+1 < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) (wide : 3 ≤ slice) :
    let a := node req r x q addr y
    let n := a.ctrl.ticks+2
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    let u := publishedAt p req a j
    Runtime p req d (.handoff a) ↔
      (req.oracle req.next = true → Offset.Alone.Safe m (.running
        ((resume p req a j).resume 1 10 (yes (code r x q) n u)))) := by
  intro a n d m u
  let b : Raw.Budget := ⟨(position r x q y).ticks+2+3,req.budget.depth⟩
  have paid : (position r x q y).ticks+2+(if req.oracle req.next then 3 else 2) ≤ b.steps := by
    unfold b
    split <;> simp
  apply remaining h ok id filled d room paid j mk
  obtain ⟨_,seen,_,_,branch⟩ := switched h ok filled d room paid
  cases Option.some.inj (seen.symm.trans mk)
  have fit := loaded h ok filled seen
  have ctrl := positionAfter h (sites h ok).1 room j
  have scan := (sites h ok).2.2.2.2.1
  have slots := active h ok filled room seen
  unfold action
  split at branch
  · rw [branch.1]
    exact OptionStep.scheduled (mode := mode) fit ctrl scan slots wide branch.1 (Nat.le_refl _)
      req.budget req.oracle service minimum level worker
  · obtain ⟨v,no,cost,_⟩ := branch
    rw [no]
    exact OptionStep.scheduled (mode := mode) fit ctrl scan slots wide no (by
      change v.ctrl.ticks ≤ _
      rw [cost]
      exact Nat.le_succ _) req.budget req.oracle service minimum level worker

#print axioms active
#print axioms scheduled
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
