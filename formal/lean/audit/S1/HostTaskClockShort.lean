import HostTaskClockGrant

/-! A smaller clock cannot select the denial branch of a successful
    option. A short diagnostic checks the same underlying grant. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

variable {b budget : Raw.Budget} {u t : Mutex.Start} {k : Tasks.Kind}
    {answer : Option Raw.Full.Value} {a : HostBox.Request emptyObs}

theorem grantOnly (ok : unwrap p b q k = some (u,none))
    (other : unwrap p budget q k = some (t,answer)) : answer = none := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def]
    at ok other
  obtain ⟨_,_,v,s,read,ok⟩ := ok
  obtain ⟨_,_,w,f,found,other⟩ := other
  cases Option.some.inj (read.symm.trans found)
  split at ok
  case isFalse =>
    cases k <;> simp [Option.bind_eq_some_iff] at ok
  rename_i granted
  rw [if_pos granted] at other
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at other
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := other
  rfl

theorem tooShort (ok : unwrap p b q k = some (u,none))
    (depth : budget.depth = b.depth) (short : budget.steps < u.ctrl.ticks)
    (low : budget.steps ≤ b.steps) (within : u.ctrl.ticks ≤ q.ctrl.ticks+4) :
    (option p budget q k).action = .fault .limit := by
  have long := paidOption ok (budget := {budget with steps := max budget.steps (q.ctrl.ticks+4)})
    depth (Nat.le_trans within (Nat.le_max_right _ _))
  cases found : unwrap p budget q k with
  | none =>
    cases room : spent Raw.machine budget q.ctrl <;>
      simp [option,found,diagnose,long,short,bound,room,Decision.action]
  | some pair =>
    obtain ⟨t,answer⟩ := pair
    cases grantOnly ok found
    cases Option.some.inj ((laterOption found low depth).symm.trans ok)
    cases room : spent Raw.machine budget q.ctrl <;>
      simp [option,found,short,bound,room,Decision.action]

theorem shortOption (here : q.ctrl.live.fid = 10) (unseen : current q = none)
    (ready : selected q k = true) (ok : unwrap p b q k = some (u,none))
    (depth : a.budget.depth = b.depth) (short : a.budget.steps < u.ctrl.ticks)
    (low : a.budget.steps ≤ b.steps) (within : u.ctrl.ticks ≤ q.ctrl.ticks+4)
    (worker : Raw.Budget) :
    (checkedMachine p a worker).dispatch q = .fault .limit := by
  have reject := tooShort ok depth short low within
  have no : publication p a.budget q = false := by
    simp [publication,make,wrapper,unseen]
  simp only [checkedMachine,machine,driver,make,unseen,Option.bind_eq_bind,Option.bind_none,
    fallback,wrapper,checkedTail,classify,here,bne_self_eq_false,Bool.false_eq_true,ite_false,no]
  cases k with
  | atomic =>
    change (q.aux 14).isSome = true at ready
    rw [if_pos ready]
    exact reject
  | mutex =>
    simp only [selected,Bool.and_eq_true,Option.isNone_iff_eq_none] at ready
    simp only [ready.1,Option.isSome_none,Bool.false_eq_true,ite_false,if_pos ready.2]
    exact reject

#print axioms grantOnly
#print axioms tooShort
#print axioms shortOption
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
