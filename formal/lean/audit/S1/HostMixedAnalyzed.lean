import HostMixedTriple

/-! The actual first two constructors, wrappers and option branches
    have a fixed three-turn cost each. Their complement checks can
    contribute only the publication ticks to the service threshold. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


variable {c : Tasks.Cell Raw.Full.Value} {kind : Tasks.Kind}
    {dest : Mutex.Start} {minimum slice steps : Nat}

theorem process (ok : Clock.install p (recap a 38) q r.cells.next kind = some (c,dest))
    (room : 38 ≤ minimum) (n slice : Nat) (worker : Raw.Budget) :
    let m := Clock.renew p a minimum slice worker
    let t := Clock.installed r c dest
    advance m (n+3) r q = advance m n t dest ∧
    ∃ cutoff, (cutoff = none ∨ cutoff = some (q.ctrl.ticks+1)) ∧
      threshold p a.budget.depth a.oracle m (n+3) r q =
        both cutoff (threshold p a.budget.depth a.oracle m n t dest) := by
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨req,made,w,wrap,_,⟨⟨⟨noneAt,here⟩,ready⟩,space⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i result pass
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,fits,rfl,rfl⟩ := ok
  let m := Clock.renew p a minimum slice worker
  let b := (recap a 38).budget
  let v := registered p b q req r.cells.next
  let z := Constructor.result p b v w a.oracle
  have same : machine p b a.oracle m = m := Clock.renewAt room p a slice worker
  have create : m.dispatch q = .newCell req.cell (registered p b q req) := by
    rw [← same]
    simp only [machine,driver,b,made]
  have deliver : m.dispatch v = .next z := by
    rw [← same]
    exact again wrap _ _
  let supplied := recap a (Clock.allowedUntil minimum slice z)
  have covered : b.steps ≤ supplied.budget.steps :=
    Nat.le_trans room (Clock.included z minimum slice).1
  have paid : result.ctrl.ticks ≤ supplied.budget.steps := Nat.le_trans fits covered
  have consume : m.dispatch z = .next result := Clock.optionStep (a := supplied) here noneAt ready
    (Nat.lt_of_lt_of_le space covered) (Clock.paidOption pass rfl paid) paid worker
  exact three made create rfl deliver noneAt consume n

theorem analyzed (h : Clock.Ready bs p a s) (room : 57 ≤ minimum)
    (slice : Nat) (worker : Raw.Budget) :
    let m := Clock.renew p a minimum slice worker
    let cap := threshold p a.budget.depth a.oracle m 7 (Clock.pool s.initial) s.initial
    advance m 7 (Clock.pool s.initial) s.initial = .running (Guard.launch s) ∧
      (cap = none ∨ cap = some 29 ∨ cap = some 34) := by
  let m := Clock.renew p a minimum slice worker
  let t := Clock.installed (Clock.pool s.initial) ⟨.mutex,2,s.mu⟩ s.middle
  have enough : 38 ≤ minimum := by omega
  obtain ⟨one,x,yes,first⟩ := process (r := Clock.pool s.initial) (kind := .mutex)
    (a := a) h.first enough 4 slice worker
  obtain ⟨two,y,ok,second⟩ := process (r := t) (kind := .atomic)
    (a := a) h.second enough 1 slice worker
  rw [h.ticks.1] at yes
  rw [h.ticks.2.1] at ok
  let n := Clock.allowedUntil minimum slice s.parent
  have enough' : 57 ≤ n := Nat.le_trans room (Clock.included s.parent minimum slice).1
  have go : m.dispatch s.parent = .next s.launch :=
    ((h.admission (n := n) (by omega)).accepted (by rw [h.cost];exact enough') worker).1
  have final : threshold p a.budget.depth a.oracle m 1 s.table s.parent = none := by
    simp only [threshold,go,unasked h.clear.1,both]
  have lastMove : advance m 1 s.table s.parent = .running (Guard.launch s) := by
    rw [advance,go]
    rfl
  constructor
  · exact one.trans (two.trans lastMove)
  change threshold p a.budget.depth a.oracle m 4 t s.middle =
    both y (threshold p a.budget.depth a.oracle m 1 s.table s.parent) at second
  change threshold p a.budget.depth a.oracle m 7 (Clock.pool s.initial) s.initial =
    both x (threshold p a.budget.depth a.oracle m 4 t s.middle) at first
  rw [first,second,final]
  rcases yes with rfl|rfl <;> rcases ok with rfl|rfl <;> decide

#print axioms process
#print axioms analyzed
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
