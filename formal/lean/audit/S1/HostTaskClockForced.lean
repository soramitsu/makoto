import HostTaskClockDeadline

/-! Each checked installation fixes every scheduler choice, from an
    expired constructor, through a short publication or option, to the
    successfully installed reference. No schedule bound is assumed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept.Choices (Solo Forced Unique paused)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {r start : Mutex.Table}
    {u : Mutex.Start} {k : Tasks.Kind} {c : Tasks.Cell Raw.Full.Value}
    {m : Mutex.Machine} {i n : Nat}

def count (first n i : Nat) :=
  if n = first then i+1 else if n = first+1 then i+2 else i+3

def through (last n : Nat) (r : Mutex.Table) : PoolState emptyObs :=
  if n < last then .fault .limit else .running r

theorem stopped (live : Solo r q) (halt : m.dispatch q = .fault .limit) :
    Unique m r (.fault .limit) := by
  intro t
  rw [paused (live.row halt)]
  simp

private theorem lastResume (r : Mutex.Table) (c : Tasks.Cell Raw.Full.Value) (q t u : Mutex.Start) :
    ((installed r c q).resume 1 10 t).resume 1 10 u = installed r c u := by
  simp only [installed,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq]
  exact ⟨⟨trivial,by funext j;split <;> simp_all⟩,trivial⟩

theorem forceInstall (ok : install p a q r.cells.next k = some (c,u))
    (ticks : u.ctrl.ticks = q.ctrl.ticks + 5) (low : q.ctrl.ticks ≤ n)
    (live : Solo r q) (prior : Forced (checkedMachine p (recap a n) worker) start i (.running r)) :
    Forced (checkedMachine p (recap a n) worker) start (count q.ctrl.ticks n i)
      (through u.ctrl.ticks n (installed r c u)) ∧ Solo (installed r c u) u := by
  refine ⟨?_,live.resume u⟩
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨d,made,x,wrap,_,⟨⟨⟨unseen,here⟩,ready⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i w pass
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,fits,rfl,rfl⟩ := ok
  let a' := recap a n
  let m := checkedMachine p a' worker
  let v := registered p a.budget q d r.cells.next
  let z := result p a.budget v x a.oracle
  obtain ⟨_,_,call,_⟩ := (prepared made).source
  obtain ⟨_,_,_,_,called,_⟩ := (verified wrap).call
  have time : v.ctrl.ticks = q.ctrl.ticks+1 := call.tick
  have cost : z.ctrl.ticks = v.ctrl.ticks+1 := called.tick
  have atV : v.ctrl.live.fid = 10 := (wrapFid wrap a.oracle).symm.trans here
  have atQ : q.ctrl.live.fid = 10 := (makeFid made r.cells.next).symm.trans atV
  have cap : a'.budget.steps = n := rfl
  have known : w.ctrl.ticks ≤ a.budget.steps := fits
  unfold count through
  split
  · rename_i equal
    rw [if_pos (by omega)]
    exact .step prior (stopped live (spentMake (a := a') made atQ equal.symm rfl worker))
  rename_i later
  obtain ⟨makeEq,regEq⟩ := sameMake call.room
    (show q.ctrl.ticks < a'.budget.steps by omega) rfl p d r.cells.next
  have doMake : m.dispatch q = .newCell d.cell (registered p a'.budget q d) := by
    simp [m,machine,driver,makeEq,made]
  have first : Forced m start (i+1) (.running (installed r d.cell v)) := by
    have only := live.allocate doMake
    rw [regEq] at only
    exact .step prior only
  have solo : Solo (installed r d.cell v) v := live.resume v
  split
  · rename_i equal
    rw [if_pos (by omega)]
    exact .step first (stopped solo (spentWrapper (a := a') wrap atV (time.trans equal.symm) rfl worker))
  rename_i later'
  obtain ⟨wrapEq,pubEq⟩ := sameWrapper called.room
    (show v.ctrl.ticks < a'.budget.steps by omega) rfl p x a.oracle
  have doWrap : m.dispatch v = .next z := by
    have same : a'.oracle = a.oracle := rfl
    have got := wrapEq.trans wrap
    simp only [m,machine,driver,v,exclusive (verified got),fallback,got,same,pubEq,z]
  have second := first.step (solo.go doWrap)
  have last := solo.resume z
  split
  · rename_i short
    have no : m.dispatch z = .fault .limit := shortOption (a := a') here unseen ready pass rfl
      (show a'.budget.steps < w.ctrl.ticks by omega) (by omega)
      (show w.ctrl.ticks ≤ z.ctrl.ticks+4 by omega) worker
    exact second.step (stopped last no)
  rename_i enough
  have paid : w.ctrl.ticks ≤ a'.budget.steps := by omega
  have yes : m.dispatch z = .next w := optionStep here unseen ready
    (show z.ctrl.ticks < a'.budget.steps by omega) (paidOption pass rfl paid) paid worker
  rw [← lastResume r d.cell v z w]
  exact second.step (last.go yes)

#print axioms stopped
#print axioms forceInstall
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
