import HostTaskRoundJoint

/-! Obtain both cells from the original handoff. Check the
    mutex at construction and the literal consumed by the second
    constructor. The four steps are forced for every scheduler. -/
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

open Choices (Forced Solo Unique)
variable {k : Nat} {out : Choices.State}

def install (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget)
    (q : Mutex.Start) : Option Mutex.Table := do
  let m := scheduled p a worker
  let one ← initialized m q
  let some (.live 10 u) := one.tasks.read 1 | none
  let .next v := m.dispatch u | none
  let .next w := m.dispatch v | none
  let d ← make p a.budget w
  guard (zeroOperand d)
  return added ((one.resume 1 10 v).resume 1 10 w) d.cell (registered p a.budget w d)

theorem soloFirst (q : Mutex.Start) : Solo (freshPool q) q := by
  refine ⟨rfl,?_⟩
  intro i ne
  simp [freshPool,Tasks.Table.push,Tasks.Table.put,Tasks.Table.empty,ne]

theorem soloCell (ok : initialized m q = some r) :
    Unique m (freshPool q) (.running r) ∧ r.cells.next = 2 ∧ ∃ u, Solo r u := by
  unfold initialized at ok
  split at ok <;> try contradiction
  rename_i c k made
  split at ok <;> try contradiction
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  exact ⟨(soloFirst q).allocate made,rfl,k 1,(soloFirst q).resume (k 1)⟩

theorem installed (ok : install p a worker q = some t) :
    Forced (scheduled p a worker) (freshPool q) 4 (.running t) ∧ Joint t ∧ Counter t 0 := by
  let m := scheduled p a worker
  obtain ⟨one,first,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨forced,next,u,solo⟩ := soloCell first
  obtain ⟨_,inv⟩ := initializedStats first
  simp only [solo.1] at ok
  split at ok <;> try contradiction
  rename_i v second
  split at ok <;> try contradiction
  rename_i w third
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨d,made,_,zero,rfl⟩ := ok
  have fourth : m.dispatch w = .newCell d.cell (registered p a.budget w d) := by
    simp only [m,machine,driver,made]
  let two := one.resume 1 10 v
  let three := two.resume 1 10 w
  let four := added three d.cell (registered p a.budget w d)
  have all : Forced m (freshPool q) 4 (.running four) :=
    .step (.step (.step (.step .start forced) (solo.go second)) ((solo.resume v).go third))
      (((solo.resume v).resume w).allocate fourth)
  have rest : Forced m one 3 (.running four) :=
    .step (.step (.step .start (solo.go second)) ((solo.resume v).go third))
      (((solo.resume v).resume w).allocate fourth)
  have counter : Counter four 0 := by
    have bound : three.cells.next = 2 := next
    refine ⟨by change 2 < three.cells.next + 1;omega,?_⟩
    simp [four,added,Tasks.Table.push,Tasks.Table.put,bound,zeroCell (a := a) made zero]
  obtain ⟨_,log⟩ := logExists all.reached
  obtain ⟨x,y,stats,_⟩ := inv.preserved scheduledOps rest.reached
  exact ⟨all,⟨log.carryingOf scheduledPool (firstRoster q),⟨x,y,stats⟩,⟨0,counter⟩⟩,counter⟩


#print axioms soloFirst
#print axioms soloCell
#print axioms installed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
