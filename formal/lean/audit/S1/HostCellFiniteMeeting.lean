import HostCellFiniteReframe
import HostCellJoinedPath
import TaskSelection

/-! The task and notification move together. The caller stays in the pool
    while waiting. Its saved post-call control is used only after a wake.
    Worker selection reads the continuation from the same task table. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Raw.Full.Goal hiding present
open Joint (present)
open Park (codes)
open Park.Recheck (limit)

inductive Phase where
  | atCall
  | waiting (c : WorkerTurn.Config)
  | resumed

inductive Turn where
  | parent
  | worker

structure Snapshot where
  pool : Table
  status : Cooperative.Meta Raw.Full.Value
  phase : Phase

def reply (r : Table) (m : Cooperative.Meta Raw.Full.Value) (d : Park.Destination) :
    Option Snapshot :=
  match d with
  | .returned q => some ⟨present r q,m,.resumed⟩
  | _ => none

def caller (p : Schema.Program) (b : Raw.Budget) (now : Nat)
    (results : Cooperative.Codes Raw.Full.Value) (s : Snapshot) : Option Snapshot := do
  let some (.live 10 u) := s.pool.tasks.read 1 | none
  match s.phase with
  | .atCall =>
    let c ← Park.park p b u
    let (m,status) := Cooperative.park results now Cooperative.never s.status
    match status with
    | none => return ⟨s.pool,m,.waiting c⟩
    | some x => reply s.pool m (Park.respond (.saved u c) x)
  | .waiting c =>
    guard s.status.wake.isSome
    let awake := Cooperative.resume Park.respond ⟨s.status,.saved u c⟩
    reply s.pool awake.status awake.continuation
  | .resumed => none

def worker (p : Schema.Program) (f : Func) (results : Cooperative.Codes Raw.Full.Value)
    (s : Snapshot) : Option Snapshot := do
  let some (.live 14 w) := s.pool.tasks.read 2 | none
  let next ← Tasks.Selection.select (full p f) s.pool 2 {}
  match next.tasks.read 2 with
  | some (.live 14 _) => return {s with pool := next}
  | some (.done 14 _) =>
    let sent ← Wake.deliver p w results s.status
    return ⟨next,sent,s.phase⟩
  | _ => none

def turn (p : Schema.Program) (f : Func) (b : Raw.Budget) (now : Nat)
    (results : Cooperative.Codes Raw.Full.Value) (s : Snapshot) : Turn → Option Snapshot
  | .parent => caller p b now results s
  | .worker => worker p f results s

def Step (p : Schema.Program) (f : Func) (b : Raw.Budget) (now : Nat)
    (results : Cooperative.Codes Raw.Full.Value) (s t : Snapshot) : Prop :=
  ∃ i, turn p f b now results s i = some t

def start (r : Table) (u : Start) : Snapshot := ⟨present r u,Park.initial,.atCall⟩

def credit (r : Table) (u : Start) : Snapshot :=
  ⟨present (Park.finished r) u,{Park.initial with permit := true},.atCall⟩

def saved (p : Schema.Program) (b : Raw.Budget) (u : Start) :=
  (Raw.step Raw.machine p b {switches := true} u.ctrl).state

def asleep (p : Schema.Program) (b : Raw.Budget) (r : Table) (u : Start) : Snapshot :=
  ⟨present r u,{Park.initial with wait := .park none},.waiting (saved p b u)⟩

def pending (p : Schema.Program) (b : Raw.Budget) (r : Table) (u : Start) : Snapshot :=
  ⟨present (Park.finished r) u,{Park.initial with wake := some (number 0 .I64)},
    .waiting (saved p b u)⟩

def result (p : Schema.Program) (b : Raw.Budget) (r : Table) (u : Start) : Snapshot :=
  ⟨present (Park.finished r) (Park.resume p b u),Park.initial,.resumed⟩

theorem overwrite : present (present r u) v = present r v := by
  simp only [present,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,
    Tasks.Table.mk.injEq,true_and,and_true]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

theorem exchange : Park.finished (present r u) = present (Park.finished r) u := by
  simp only [present,Park.finished,Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,
    Tasks.Table.mk.injEq,true_and,and_true]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

#print axioms overwrite
#print axioms exchange

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
