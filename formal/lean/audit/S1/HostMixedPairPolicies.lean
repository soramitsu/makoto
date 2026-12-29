import HostMixedPairCases

/-! A caller at entry tick 38 can override both allocation choices
    before the policy takes control. The selected service cannot
    replace either visible publication or the incoming ownership. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3700000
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

namespace Prefix
variable {minimum slice extra : Nat} {base : Drivers} {pick : Profiles.Policy}

section
variable {x : Start} {kind : Tasks.Kind} {dest : Mutex.Start}
    {cell : Tasks.Cell Raw.Full.Value} {ref : HostBox.Request emptyObs}

def forcedService (p : Schema.Program) (a ref : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  machine p (recap a 38).budget a.oracle (Clock.renew p ref minimum slice worker)

theorem keptTriple (ok : Clock.install p (recap a 38) q r.cells.next kind = some (cell,dest))
    (depth : ref.budget.depth = a.budget.depth) (room : 38 ≤ minimum)
    (slice : Nat) (worker : Raw.Budget) (n : Nat) :
    let m := forcedService p a ref minimum slice worker
    advance m (n+3) r q = advance m n (Clock.installed r cell dest) dest := by
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨req,made,w,wrap,_,⟨⟨⟨noneAt,here⟩,ready⟩,space⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i result pass
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,fits,rfl,rfl⟩ := ok
  let m := forcedService p a ref minimum slice worker
  let b := (recap a 38).budget
  let v := registered p b q req r.cells.next
  let z := Constructor.result p b v w a.oracle
  have create : m.dispatch q = .newCell req.cell (registered p b q req) := by
    simp only [m,forcedService,machine,driver,b,made]
  have deliver : m.dispatch v = .next z := again wrap _ _
  let supplied := recap ref (Clock.allowedUntil minimum slice z)
  have covered : b.steps ≤ supplied.budget.steps :=
    Nat.le_trans room (Clock.included z minimum slice).1
  have paid : result.ctrl.ticks ≤ supplied.budget.steps := Nat.le_trans fits covered
  have consume : m.dispatch z = .next result := by
    have same : (Clock.renew p ref minimum slice worker).dispatch z = .next result :=
      Clock.optionStep (a := supplied) here noneAt ready
        (Nat.lt_of_lt_of_le space covered) (Clock.paidOption pass depth paid) paid worker
    have clear : current z = none := noneAt
    simp only [m,forcedService,machine,driver,Constructor.fallback,make,wrapper,clear,
      Option.bind_eq_bind,Option.bind_none,same]
  exact (three (r := r) made create rfl deliver noneAt consume n (o := a.oracle)).1

theorem Checked.kept (h : Checked p a x) (depth : ref.budget.depth = a.budget.depth)
    (room : 38 ≤ minimum) (slice : Nat) (worker : Raw.Budget) (n : Nat) :
    let m := forcedService p a ref minimum slice worker
    advance m (n+6) (Clock.pool x.initial) x.initial = advance m n x.table x.parent := by
  let t := Clock.installed (Clock.pool x.initial) ⟨.mutex,2,x.mu⟩ x.middle
  have one := keptTriple (r := Clock.pool x.initial) (a := a) (kind := .mutex)
    h.first depth room slice worker (n+3)
  have two := keptTriple (r := t) (a := a) (kind := .atomic)
    h.second depth room slice worker n
  exact one.trans two

#print axioms keptTriple
#print axioms Checked.kept
end

/-! Test the same caller input against an arbitrary policy. An
    uncovered first accept refutes the original renewable family
    even when the policy refuses one of the initial allocations. -/

section
open Entry.Transcript (Report listen agrees turns)
variable {fd : Int} {report : Report emptyObs} {rs : Machine.Tape emptyObs}
    {x : Start} {left right : Int} {ref : HostBox.Request emptyObs}

theorem Checked.universalFault (h : Checked p a x)
    (miss : Growth.admission p x.parent = none) (depth : ref.budget.depth = a.budget.depth)
    (room : 38 ≤ minimum) (slice : Nat) (worker : Raw.Budget) :
    let m := forcedService p a ref minimum slice worker
    advance m 7 (Clock.pool x.initial) x.initial = .fault .invalid := by
  let req := recap ref (Clock.allowedUntil minimum slice x.parent)
  have stop : (Clock.renew p ref minimum slice worker).dispatch x.parent = .fault .invalid :=
    h.unservedBy miss req worker
  have bad : (forcedService p a ref minimum slice worker).dispatch x.parent = .fault .invalid := by
    simp [forcedService,machine,driver,make,wrapper,Constructor.fallback,h.clear.1,stop]
  dsimp only
  rw [h.kept depth room slice worker 1,advance,bad]

theorem allPolicies (ok : echo bs = some p) (ready : check p = true)
    (read : listen bs fd = some (p,report)) (same : agrees rs report.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (h : Checked p (packet pick n rs) x)
    (miss : Growth.admission p x.parent = none) (room : 38 ≤ minimum)
    (other : Profiles.Policy) (worker : Raw.Budget) (extra : Nat) (prior : Drivers) :
    ¬ Certified bs p (relative (Profiles.install other p minimum worker (.renewable extra) prior)) := by
  intro cert
  let base := Profiles.install other p minimum worker (.renewable extra) prior
  let a := packet pick n rs
  let ref := packet other n rs
  have use : Profiles.Uses other p base minimum worker (.renewable extra) := Profiles.installed prior
  have enough : Entry.Transcript.allowance fd ≤ 38 := by
    simp [Entry.Transcript.allowance,Int.not_lt.mpr yes]
  have all := ((Offset.certificate ok ready base).mp cert).1
  have met := all fd report read rs same yes n 38 fuel enough a.oracle
  have parsed := (Transcript.checked ok).1
  have start : Dispatch.read bs a = .handoff x.initial := by
    rw [Dispatch.read,EchoLock.decodeExact,parsed]
    exact h.start
  change Runtime p a (base emptyObs (input 0 n 38)) (Dispatch.read bs a) at met
  rw [start,issued use n 38 rs] at met
  let m := forcedService p a ref minimum (extra+1) worker
  have safe : After m (Tasks.initial 10 x.initial) (JobSafe m) := met
  have actual := (residual m x.initial 7).mp safe
  rw [h.universalFault (ref := ref) miss rfl room (extra+1) worker] at actual
  exact actual

theorem allReviewed (ok : echo bs = some p) (ready : check p = true)
    (read : listen bs fd = some (p,report))
    (hit : review p report fd pick n rs = some (x,left,right))
    (room : 38 ≤ minimum) (other : Profiles.Policy) (worker : Raw.Budget)
    (extra : Nat) (prior : Drivers) :
    ¬ Certified bs p (relative (Profiles.install other p minimum worker (.renewable extra) prior)) := by
  simp only [review,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨_,⟨same,yes,fuel⟩,z,before,f,slot,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i retry
  have h := checked before
  exact allPolicies ok ready read (matchedTape same) yes fuel h (h.noAdmission slot retry)
    room other worker extra prior

#print axioms Checked.universalFault
#print axioms allPolicies
#print axioms allReviewed
end

end Prefix
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
