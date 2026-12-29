import HostTaskRoundInstall

/-! A checked lock always has a successful callback. Classify
    every remaining step from a live row, including explicit faults
    and main returns. Being enabled alone does not imply safety. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

variable {out : Choices.State} {why : Raw.Full.Fault}

def PointsAtFirst : Mutex.Act → Prop
  | .withLock id _ _ => id = 1
  | _ => True

def Located (m : Mutex.Machine) (r : Mutex.Table) : Prop :=
  ∀ i tag q, r.tasks.read i = some (.live tag q) → PointsAtFirst (m.dispatch q)

theorem enabledAction (source : Origin p worker q act) (birth : BirthAction p q act)
    (localOp : CounterOp act) (atFirst : PointsAtFirst act) (inv : Joint r) :
    ∃ out, Tasks.Fire m r i tag act out := by
  cases act with
  | next => exact ⟨_,.next⟩
  | host => contradiction
  | ret =>
    by_cases main : i = Tasks.mainId
    · exact ⟨_,.exit main⟩
    exact ⟨_,.finish main⟩
  | fault => exact ⟨_,.fault⟩
  | spawn => exact ⟨_,.spawnNo⟩
  | join => contradiction
  | newCell => exact ⟨_,.newCell⟩
  | intoInner => contradiction
  | withLock id ty call =>
    change id = 1 at atFirst
    subst id
    obtain ⟨_,_,stats⟩ := inv.state
    obtain ⟨rfl,_,_,_,_,_,_,_,_,_,_,_,rfl,update,_⟩ := recordStep source stats
    exact ⟨_,.withLock (oracle := fun _ => false) stats.cell update.paid⟩
  | atomic id ty op =>
    obtain ⟨rfl,rfl,_⟩ := localOp
    obtain ⟨_,counter⟩ := inv.count
    exact ⟨_,.atomic counter.value⟩

theorem Joint.enabled (inv : Joint r) (rules : Setup p worker m)
    (location : Located m r) (live : r.tasks.read i = some (.live tag q)) :
    ∃ out, Tasks.Fire m r i tag (m.dispatch q) out :=
  enabledAction (rules.cells q).1 (rules.pool.birth q) (rules.cells q).2
    (location i tag q live) inv

theorem Joint.moves (inv : Joint r) (rules : Setup p worker m) (location : Located m r) :
    ∃ out, Tasks.Step m (.running r) out := by
  obtain ⟨q,live⟩ := inv.jobs.parent
  obtain ⟨out,fire⟩ := inv.enabled rules location live
  exact ⟨out,.schedule live fire⟩

theorem explicitFault (source : Origin p worker q act) (atFirst : PointsAtFirst act)
    (inv : Joint r) (hit : Tasks.Fire m r i tag act (.fault why)) : act = .fault why := by
  cases act <;> try solve | cases hit <;> rfl
  rename_i id ty call
  change id = 1 at atFirst
  subst id
  obtain ⟨_,_,stats⟩ := inv.state
  exact False.elim (noLockFault source stats hit)

theorem Joint.fault_iff (inv : Joint r) (rules : Setup p worker m) (location : Located m r) :
    Tasks.Step m (.running r) (.fault why) ↔
      ∃ i tag q, r.tasks.read i = some (.live tag q) ∧ m.dispatch q = .fault why := by
  constructor
  · rintro ⟨live,fire⟩
    exact ⟨_,_,_,live,explicitFault (rules.cells _).1 (location _ _ _ live) inv fire⟩
  · rintro ⟨i,tag,q,live,fault⟩
    apply Tasks.Step.schedule live
    rw [fault]
    exact .fault


#print axioms enabledAction
#print axioms Joint.enabled
#print axioms Joint.moves
#print axioms explicitFault
#print axioms Joint.fault_iff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
