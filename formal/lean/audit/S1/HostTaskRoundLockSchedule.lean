import HostTaskRoundLockPay

/-! Interpret the grant bit only for the parent. Resolve
    worker locks from their callback and the current payload. Start
    the statistics proof at the actual first constructor. -/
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

abbrev Turns := List (Nat × Bool)
variable {ds : Turns}

def chooseTurn (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (r : Mutex.Table) (i : Nat) (yes : Bool) : Option Mutex.Table :=
  if i == 1 then
    match Coverage.execute m (.running r) [(i,yes)] with
    | some (.running t) => some t
    | _ => none
  else if yes then none else payWorker p worker m r i

def drive (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (r : Mutex.Table) : Turns → Option Mutex.Table
  | [] => some r
  | (i,yes)::ds => (chooseTurn p worker m r i yes).bind (fun u => drive p worker m u ds)

theorem tookTurn (ops : CellOps p worker m) (ok : chooseTurn p worker m r i yes = some t) :
    Tasks.Reachable m (.running r) (.running t) := by
  unfold chooseTurn at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i u hit
    cases ok
    exact Coverage.replayed hit .refl
  split at ok <;> try contradiction
  exact .step .refl (workerPaid ops ok).step

theorem driven (ops : CellOps p worker m) (ok : drive p worker m r ds = some t) :
    Tasks.Reachable m (.running r) (.running t) := by
  induction ds generalizing r with
  | nil => cases ok;exact .refl
  | cons pair ds ih =>
    obtain ⟨i,yes⟩ := pair
    obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact Growth.append (tookTurn ops first) (ih rest)

def initialized (m : Mutex.Machine) (q : Mutex.Start) : Option Mutex.Table := do
  let .newCell c k := m.dispatch q | none
  let .mutex := c.kind | none
  guard (c.tag == 2 && c.value == stats 0 0)
  return added (freshPool q) c k

theorem initializedStats (ok : initialized m q = some r) :
    Tasks.Reachable m (Tasks.initial 10 q) (.running r) ∧ Statistics r 0 0 := by
  unfold initialized at ok
  split at ok <;> try contradiction
  rename_i c k made
  split at ok <;> try contradiction
  rename_i kind
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨tag,value⟩,rfl⟩ := ok
  refine ⟨.step .refl ?_,⟨by exact Nat.lt_succ_self 1,?_,by decide⟩⟩
  · have live : (freshPool q).tasks.read 1 = some (.live 10 q) := rfl
    apply Tasks.Step.schedule live
    rw [made]
    exact .newCell
  · change some c = _
    exact congrArg some (show c = ⟨.mutex,2,stats 0 0⟩ by rw [← kind,← tag,← value])


#print axioms tookTurn
#print axioms driven
#print axioms initializedStats
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
