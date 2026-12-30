import HostMixedWrapRenewListener

/-! The first publication consumes exactly one turn at the actual
    registered parent. The table still has one live task. This
    equivalence does not depend on a successful allocation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Renew
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept
variable {mode : OptionStep.Mode} {p : Schema.Program} {f g w : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a : Mutex.Start} {t : Mutex.Table}

theorem tableIff (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (time : (position r x q y).ticks < req.budget.steps)
    (short : req.budget.steps ≤ (position r x q y).ticks+1)
    (mk : make p req.budget (node req r x q addr y) = some j) (wide : 0 < slice)
    (depth : req.budget.depth = service.budget.depth) :
    let z := reference req service (position r x q y).ticks
    let d := serving p service level minimum slice worker mode
    let m := machine p req.budget req.oracle d
    Offset.Alone.Safe m (.running (FirstWrap.resume p req (node req r x q addr y) j)) ↔
      Offset.Alone.Safe m (.running (FirstWrap.resume p z (node z r x q addr y) j)) := by
  intro z d m
  let a := node z r x q addr y
  let v := registered p z.budget a j 1
  let t := table p z.budget a j
  let u := publishedAt p z a j
  have tiny : ¬ a.ctrl.ticks+1 < req.budget.steps := Nat.not_lt.mpr short
  have more : a.ctrl.ticks+1 < z.budget.steps := by
    have enough : a.ctrl.ticks+2+3+1 < z.budget.steps := clock req service (position r x q y).ticks
    omega
  have current : FirstWrap.resume p req a j = t := by
    have reg : registered p z.budget a j 1 = registered p req.budget a j 1 :=
      (funded mk time service).2
    have idx : (freshTable a).cells.next = 1 := rfl
    simp only [FirstWrap.resume,if_neg tiny,t,table,update,idx,reg]
  have only : Only t v := (alone a).resume v
  have step : m.dispatch v = .next u := publication h ok filled time short mk wide depth
  change Offset.Alone.Safe m (.running (FirstWrap.resume p req a j)) ↔
    Offset.Alone.Safe m (.running (FirstWrap.resume p z a j))
  rw [current,FirstWrap.resume,if_pos more]
  refine (Offset.Alone.reduce (m := m) only 1).trans ?_
  rw [Offset.Alone.run,step]
  rfl

theorem optionIff (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (room : (position r x q y).ticks+1 < req.budget.steps)
    (mk : make p req.budget (node req r x q addr y) = some j) (wide : 3 ≤ slice)
    (b : Raw.Budget) (o : Heap.Oracle) :
    let a := node req r x q addr y
    let d := serving p service level minimum slice worker mode
    let m := machine p b o d
    Offset.Alone.Safe m (.running (FirstWrap.resume p req a j)) ↔
      (req.oracle req.next = true →
        Offset.Alone.Safe m (.running (Counter.before p req r x q addr y j))) := by
  intro a d m
  let u := publishedAt p req a j
  let t := FirstWrap.resume p req a j
  have only : Only t u := by
    have paid : a.ctrl.ticks+1 < req.budget.steps := room
    unfold t
    rw [FirstWrap.resume,if_pos paid]
    exact ((alone a).resume (registered p req.budget a j 1)).resume u
  let budget : Raw.Budget := ⟨(position r x q y).ticks+2+3,req.budget.depth⟩
  have paid : (position r x q y).ticks+2+(if req.oracle req.next then 3 else 2) ≤ budget.steps := by
    unfold budget
    split <;> simp
  have fit := FirstWrap.loaded h ok filled mk
  have ctrl := FirstWrap.positionAfter h (sites h ok).1 room j
  have scan := (sites h ok).2.2.2.2.1
  have slots := FirstWrap.active h ok filled room mk
  obtain ⟨_,seen,_,_,branch⟩ := FirstWrap.switched h ok filled d room paid
  have eq := Option.some.inj (seen.symm.trans mk)
  rw [eq] at branch
  refine (Offset.Alone.reduce (m := m) only 1).trans ?_
  rw [Offset.Alone.run]
  split at branch
  next grant =>
    have step : m.dispatch u = .next (Counter.start p req r x q addr y j) :=
      OptionStep.scheduled (mode := mode) fit ctrl scan slots wide branch.1 (Nat.le_refl _)
        b o service minimum level worker
    rw [step,imp_iff_right grant]
    rfl
  next deny =>
    obtain ⟨v,no,cost,_⟩ := branch
    have step : m.dispatch u = .ret (number 2 .U8) :=
      OptionStep.scheduled (mode := mode) fit ctrl scan slots wide no (by
        change v.ctrl.ticks ≤ _
        rw [cost]
        exact Nat.le_succ _) b o service minimum level worker
    rw [step]
    exact ⟨fun _ grant => False.elim (deny grant),fun _ => Offset.Alone.exitSafe⟩

#print axioms tableIff
#print axioms optionIff
end Reader.Limit.Decision.FirstWrap.Renew
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
