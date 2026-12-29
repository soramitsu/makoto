import HostTaskGrowthWhole
import HostTaskCyclePool

/-! During the parent reply and charge the scheduler may change
    the parent and its counter only. Reject a missing cell or any
    different action at a charge site. -/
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

def localStep (m : Mutex.Machine) (r : Mutex.Table) (charge : Bool) : Option Mutex.Table := do
  let some (.live 10 q) := r.tasks.read 1 | none
  match charge,m.dispatch q with
  | false,.next w => some (r.resume 1 10 w)
  | true,.atomic 2 3 op =>
    let old ← readCell r 2 .atomic 3
    let (v,x) := op.commit (m.wrap 3) old
    return (r.resume 1 10 v).replaceCell 2 (some ⟨.atomic,3,x⟩)
  | _,_ => none

structure Local (m : Mutex.Machine) (r t : Mutex.Table) : Prop where
  path : Tasks.Reachable m (.running r) (.running t)
  cursor : t.tasks.next = r.tasks.next
  workers : ∀ i, i ≠ 1 → t.tasks.read i = r.tasks.read i
  cells : ∀ i, i ≠ 2 → t.cells.read i = r.cells.read i

theorem Local.here (m : Mutex.Machine) (r : Mutex.Table) : Local m r r :=
  ⟨.refl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Local.thenStep (first : Local m r t) (last : Local m t u) : Local m r u :=
  ⟨Growth.append first.path last.path,last.cursor.trans first.cursor,
    fun i ne => (last.workers i ne).trans (first.workers i ne),
    fun i ne => (last.cells i ne).trans (first.cells i ne)⟩

theorem fired (ok : localStep m r charge = some t) : Local m r t := by
  unfold localStep at ok
  split at ok <;> try contradiction
  rename_i q live
  split at ok <;> try contradiction
  · rename_i w _ action
    cases ok
    exact ⟨.step .refl (.schedule live (by rw [action];exact .next)),rfl,
      fun i ne => by simp [Tasks.Pool.resume,Tasks.Table.put,ne],fun _ _ => rfl⟩
  · rename_i op _ action
    obtain ⟨old,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨.step .refl (.schedule live (by rw [action];exact .atomic (readCell_iff.mp hit))),rfl,
      fun i ne => by simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne],
      fun i ne => by simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]⟩

def settle (m : Mutex.Machine) (r : Mutex.Table) (yes : Bool) : Option Mutex.Table := do
  let after ← localStep m r false
  let paid ← if yes then some after else localStep m after true
  localStep m paid false

theorem settled (ok : settle m r yes = some t) : Local m r t := by
  cases yes
  · simp only [settle,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,step,z,mid,done⟩ := ok
    exact ((fired step).thenStep (fired mid)).thenStep (fired done)
  · simp only [settle,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,step,z,mid,done⟩ := ok
    cases mid
    exact (fired step).thenStep (fired done)


#print axioms Local.here
#print axioms Local.thenStep
#print axioms fired
#print axioms settled
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
