import HostTaskClockRenew

/-! A new allowance may be chosen between any two scheduler
    selections. Replay the constructor, its publication and the
    option branch on the same incoming slots. Each allowance
    covers the recorded step before it is used. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Mutex.Accept.Choices (Forced Solo)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {minimum slice : Nat}
    {r start : Mutex.Table} {u : Mutex.Start} {k : Tasks.Kind} {c : Tasks.Cell Raw.Full.Value}
    {s : Setup}

theorem installAgain (ok : install p (recap a 38) q r.cells.next k = some (c,u))
    (enough : 38 ≤ minimum) (live : Solo r q)
    (prior : Forced (renew p a minimum slice worker) start n (.running r)) :
    Forced (renew p a minimum slice worker) start (n+3) (.running (installed r c u)) ∧
    Solo (installed r c u) u := by
  refine ⟨?_,live.resume u⟩
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨d,made,x,wrap,_,⟨⟨⟨unseen,here⟩,ready⟩,space⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i w pass
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,fits,rfl,rfl⟩ := ok
  let m := renew p a minimum slice worker
  let initial := recap a 38
  let v := registered p initial.budget q d r.cells.next
  let z := result p initial.budget v x a.oracle
  have same : machine p initial.budget a.oracle m = m := renewAt enough p a slice worker
  have create : m.dispatch q = .newCell d.cell (registered p initial.budget q d) := by
    rw [← same]
    simp only [machine,driver,initial,made]
  have deliver : m.dispatch v = .next z := by
    rw [← same]
    simp only [machine,driver,Constructor.fallback,v,initial,exclusive (verified wrap),wrap]
    rfl
  have first : Forced m start (n+1) (.running (installed r d.cell v)) :=
    .step prior (live.allocate create)
  have only : Solo (installed r d.cell v) v := live.resume v
  have second := first.step (only.go deliver)
  let supplied := recap a (allowedUntil minimum slice z)
  have enough' : initial.budget.steps ≤ supplied.budget.steps :=
    Nat.le_trans enough (included z minimum slice).1
  have paid : w.ctrl.ticks ≤ supplied.budget.steps := Nat.le_trans fits enough'
  have consume : m.dispatch z = .next w := optionStep (a := supplied) here unseen ready
    (Nat.lt_of_lt_of_le space enough') (paidOption pass rfl paid) paid worker
  have step := second.step ((only.resume z).go consume)
  have last : (((installed r d.cell v).resume 1 10 z).resume 1 10 w) = installed r d.cell w := by
    simp only [installed,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq]
    exact ⟨⟨trivial,by funext j;split <;> simp_all⟩,trivial⟩
  rwa [last] at step

theorem Ready.renewed (h : Ready bs p a s) (enough : 57 ≤ minimum)
    (slice : Nat) (worker : Raw.Budget) :
    Forced (renew p a minimum slice worker) (pool s.initial) 7
      (.running (s.table.resume 1 10 s.launch)) := by
  let first := installed (pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle
  obtain ⟨one,alone⟩ := installAgain (r := pool s.initial) (k := .mutex)
    (start := pool s.initial) (worker := worker) (slice := slice) (a := a)
    h.first (minimum := minimum) (by omega) (Rounds.soloFirst _) .start
  obtain ⟨two,last⟩ := installAgain (r := first) (k := .atomic) (a := a)
    h.second (by omega) alone one
  let n := allowedUntil minimum slice s.parent
  have paid : 57 ≤ n := Nat.le_trans enough (included s.parent minimum slice).1
  have go := ((h.admission (n := n) (by omega)).accepted
    (by rw [h.cost];exact paid) worker).1
  exact two.step (last.go go)


#print axioms installAgain
#print axioms Ready.renewed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
