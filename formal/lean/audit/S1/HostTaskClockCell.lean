import HostTaskClockLift

/-! One checked cell installation gives three actual selections on
    any longer clock, retaining the original slots and live parent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {r : Mutex.Table}
    {u t : Mutex.Start} {k : Tasks.Kind} {c : Tasks.Cell Raw.Full.Value} {n : Nat}

def selected (q : Mutex.Start) : Tasks.Kind → Bool
  | .atomic => (q.aux 14).isSome
  | .mutex => (q.aux 14).isNone && (q.aux 9).isSome

def install (p : Schema.Program) (a : HostBox.Request emptyObs) (q : Mutex.Start)
    (id : Nat) (k : Tasks.Kind) : Option (Tasks.Cell Raw.Full.Value × Mutex.Start) := do
  let d ← make p a.budget q
  let v := registered p a.budget q d id
  let x ← wrapper p a.budget v
  let z := result p a.budget v x a.oracle
  guard ((current z).isNone && z.ctrl.live.fid == 10 && selected z k &&
    z.ctrl.ticks < a.budget.steps)
  let some (u,none) := unwrap p a.budget z k | none
  guard (u.ctrl.ticks ≤ a.budget.steps)
  return (d.cell,u)

def installed (r : Mutex.Table) (c : Tasks.Cell Raw.Full.Value) (u : Mutex.Start) :
    Mutex.Table := {r.resume 1 10 u with cells := r.cells.push c}

theorem optionStep (atParent : q.ctrl.live.fid = 10) (unseen : current q = none)
    (ready : selected q k = true) (openAt : q.ctrl.ticks < a.budget.steps)
    (ok : unwrap p a.budget q k = some (u,none)) (fits : u.ctrl.ticks ≤ a.budget.steps)
    (worker : Raw.Budget) : (checkedMachine p a worker).dispatch q = .next u := by
  have room : spent Raw.machine a.budget q.ctrl = false := by
    unfold spent
    split <;> simp [openAt]
  have go : (option p a.budget q k).action = .next u := by
    simp [option,ok,bound,room,Nat.not_lt_of_le fits,finish,Decision.action]
  simp only [checkedMachine,machine,driver,make,unseen,Option.bind_eq_bind,Option.bind_none,
    fallback,wrapper,checkedTail,classify,atParent,bne_self_eq_false,Bool.false_eq_true,ite_false,
    publication,room,Bool.false_and]
  cases k with
  | atomic =>
    change (q.aux 14).isSome = true at ready
    rw [if_pos ready]
    exact go
  | mutex =>
    simp only [selected,Bool.and_eq_true,Option.isNone_iff_eq_none] at ready
    simp only [ready.1,Option.isSome_none,Bool.false_eq_true,ite_false,if_pos ready.2]
    exact go

theorem active (r : Mutex.Table) (c : Tasks.Cell Raw.Full.Value) (u : Mutex.Start) :
    (installed r c u).tasks.read 1 = some (.live 10 u) := by
  simp [installed,Tasks.Pool.resume,Tasks.Table.put]

private theorem latest (r : Mutex.Table) (c : Tasks.Cell Raw.Full.Value) (q t u : Mutex.Start) :
    ((installed r c q).resume 1 10 t).resume 1 10 u = installed r c u := by
  simp only [installed,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq]
  exact ⟨⟨trivial,by funext i;split <;> simp_all⟩,trivial⟩

theorem installedAt (ok : install p a q r.cells.next k = some (c,u))
    (live : r.tasks.read 1 = some (.live 10 q)) (le : a.budget.steps ≤ n)
    (worker : Raw.Budget)
    (prior : Tasks.Reachable (checkedMachine p (recap a n) worker)
      (Tasks.initial 10 t) (.running r)) :
    Tasks.Reachable (checkedMachine p (recap a n) worker)
      (Tasks.initial 10 t) (.running (installed r c u)) := by
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨d,start,x,wrap,_,⟨⟨⟨unseen,here⟩,ready⟩,openAt⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i w pass
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_,fits,rfl,rfl⟩ := ok
  let a' := recap a n
  let m := checkedMachine p a' worker
  let v := registered p a.budget q d r.cells.next
  let z := result p a.budget v x a.oracle
  have more : a.budget.steps ≤ a'.budget.steps := le
  obtain ⟨make',reg'⟩ := laterMake start more rfl r.cells.next
  obtain ⟨wrap',pub'⟩ := laterWrapper wrap more rfl a.oracle
  have doMake : m.dispatch q = .newCell d.cell (registered p a'.budget q d) := by
    simp [m,machine,driver,make']
  have doWrap : m.dispatch v = .next z := by
    have same : a'.oracle = a.oracle := rfl
    simp only [m,machine,driver,v,exclusive (verified wrap'),fallback,wrap',
      same,pub',z]
  have doOption : m.dispatch z = .next w :=
    optionStep here unseen ready (Nat.lt_of_lt_of_le openAt more) (laterOption pass more rfl)
      (Nat.le_trans fits more) worker
  have first : Tasks.Step m (.running r) (.running (installed r d.cell v)) := by
    apply Tasks.Step.schedule live
    rw [doMake]
    unfold v
    rw [← reg']
    exact .newCell
  have second : Tasks.Step m (.running (installed r d.cell v))
      (.running ((installed r d.cell v).resume 1 10 z)) := by
    apply Tasks.Step.schedule (active r d.cell v)
    rw [doWrap]
    exact .next
  have finalStep : Tasks.Step m (.running ((installed r d.cell v).resume 1 10 z))
      (.running (installed r d.cell w)) := by
    have present : ((installed r d.cell v).resume 1 10 z).tasks.read 1 = some (.live 10 z) := by
      simp [Tasks.Pool.resume,Tasks.Table.put]
    apply Tasks.Step.schedule present
    rw [doOption,← latest r d.cell v z w]
    exact .next
  exact ((prior.step first).step second).step finalStep

#print axioms optionStep
#print axioms active
#print axioms installedAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
