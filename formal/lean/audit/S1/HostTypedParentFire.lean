import HostTypedParentAction

/-! Carry the parent state through schedules, including updates of
    the counter performed by other tasks while the parent waits. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace ListenerFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


def Cells (r : Mutex.Table) := r.cells.Valid fun _ c => Cell c

theorem cells (wrap : m.wrap 3 = AtomicWords.add) (before : Cells r)
    (ok : Good p q act) (fire : Tasks.Fire m r i tag act (.running t)) :
    Cells t := by
  cases fire with
  | newCell => exact before.push ok.1
  | withLock found _ => exact before.replace found (fun h => by contradiction)
  | atomic found =>
    obtain ⟨rfl,update⟩ := ok
    have old := (before.2 _ _ found).2 rfl
    apply before.replace found
    intro _
    rw [wrap]
    exact (update _ old).2
  | intoInner => exact False.elim ok
  | _ => exact before

def Row (p : Schema.Program) (q : Start) (r : Mutex.Table) :=
  1 < r.tasks.next ∧ ∃ w, r.tasks.read 1 = some (.live 10 w) ∧ Same p q w

theorem selected (wrap : m.wrap 3 = AtomicWords.add) (before : Cells r)
    (bound : 1 < r.tasks.next) (ok : Good p q act)
    (fire : Tasks.Fire m r 1 10 act (.running t)) :
    ∃ w, t.tasks.read 1 = some (.live 10 w) ∧ Same p q w := by
  cases fire <;> simp only [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,
    Tasks.Table.push,if_neg (Nat.ne_of_lt bound),if_true,Option.some.injEq,
    Tasks.Thread.live.injEq,true_and,exists_eq_left']
  case next => exact ok
  case host reply => exact ok _ reply
  case finish ne => exact absurd rfl ne
  case spawnNo => exact ok _
  case spawnYes => exact ok _
  case join => exact False.elim ok
  case newCell => exact ok.2 _
  case intoInner => exact False.elim ok
  case withLock => exact ok _
  case atomic found =>
    obtain ⟨rfl,update⟩ := ok
    rw [wrap]
    exact (update _ ((before.2 _ _ found).2 rfl)).1

theorem resumed (wrap : m.wrap 3 = AtomicWords.add) (before : Cells r) (held : Row p q r)
    (ok : Good p u act) (live : r.tasks.read i = some (.live tag u))
    (fire : Tasks.Fire m r i tag act (.running t)) : Cells t ∧ Row p q t := by
  obtain ⟨lt,w,here,prior⟩ := held
  have bound : r.tasks.next ≤ t.tasks.next := by
    cases fire <;> simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Table.push]
  refine ⟨cells wrap before ok fire,Nat.lt_of_lt_of_le lt bound,?_⟩
  by_cases eq : 1 = i
  · subst i
    cases live.symm.trans here
    obtain ⟨z,slot,fresh⟩ := selected wrap before lt ok fire
    exact ⟨z,slot,prior.trans fresh⟩
  exact ⟨w,fire.frame eq lt here,prior⟩

theorem reached (wrap : m.wrap 3 = AtomicWords.add) (driver : ∀ u, Good p u (m.dispatch u))
    (run : Tasks.Reachable m (Tasks.initial 10 q) (.running t)) : Cells t ∧ Row p q t := by
  generalize finish : Tasks.State.running t = out at run
  induction run generalizing t with
  | refl =>
    cases finish
    exact ⟨Tasks.Table.valid_empty _,Nat.lt_succ_self 1,q,rfl,same rfl⟩
  | step _ step ih =>
    cases finish
    cases step with
    | schedule live fire =>
      exact resumed wrap (ih rfl).1 (ih rfl).2 (driver _) live fire

#print axioms cells
#print axioms selected
#print axioms resumed
#print axioms reached
end ListenerFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
