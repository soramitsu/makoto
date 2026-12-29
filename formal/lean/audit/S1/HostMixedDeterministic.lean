import HostMixedSettle

/-! Reduce a one-task setup by the real driver. New cells, ordinary
    continuations, returns and faults are deterministic here. Stop
    before every other action and preserve the whole residual state. -/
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


open Mutex.Accept.Choices (Solo Forced Unique)
variable {r start : Mutex.Table} {i : Nat} {x : PoolState emptyObs}

def advance (m : Mutex.Machine) : Nat → Mutex.Table → Mutex.Start → PoolState emptyObs
  | 0,r,_ => .running r
  | n+1,r,q =>
    match m.dispatch q with
    | .newCell c k =>
      let v := k r.cells.next
      advance m n (Clock.installed r c v) v
    | .next u => advance m n (r.resume 1 10 u) u
    | .ret x => .exit x
    | .fault why => .fault why
    | _ => .running r

theorem failed {why : Raw.Full.Fault} (alone : Solo r q)
    (hit : m.dispatch q = .fault why) : Unique m r (.fault why) := by
  intro y
  rw [(alone.row hit).step]
  constructor
  · rintro (go | ⟨_,eq,_⟩)
    · cases go; rfl
    · contradiction
  rintro rfl
  exact .inl .fault

theorem forced (steps : Nat) (prior : Forced m start i (.running r)) (alone : Solo r q) :
    ∃ j, i ≤ j ∧ j ≤ i+steps ∧ Forced m start j (advance m steps r q) := by
  induction steps generalizing i r q with
  | zero => exact ⟨_,Nat.le_refl _,Nat.le_refl _,prior⟩
  | succ n ih =>
    rw [advance]
    cases act : m.dispatch q with
    | next u =>
      obtain ⟨j,a,b,h⟩ := ih (prior.step (alone.go act)) (alone.resume u)
      exact ⟨j,by omega,by omega,h⟩
    | newCell c k =>
      let v := k r.cells.next
      have atCell : Solo (Clock.installed r c v) v := alone.resume v
      obtain ⟨j,a,b,h⟩ := ih (prior.step (alone.allocate act)) atCell
      exact ⟨j,by omega,by omega,h⟩
    | ret v => exact ⟨i+1,by omega,by omega,prior.step (alone.returns act)⟩
    | fault why => exact ⟨i+1,by omega,by omega,prior.step (failed alone act)⟩
    | _ => exact ⟨i,by omega,by omega,prior⟩

def Duty (m : Mutex.Machine) : PoolState emptyObs → Prop
  | .running r => After m (.running r) (JobSafe m)
  | .exit _ => True
  | .fault _ => False

theorem terminal : After m x (JobSafe m) ↔ Duty m x := by
  cases x with
  | running r => exact Iff.rfl
  | exit v =>
    refine ⟨fun _ => trivial,?_⟩
    intro _ y path
    rcases front path with rfl | ⟨_,move,_⟩
    · simp [JobSafe]
    cases move
  | fault why => exact ⟨fun all => (all _ .refl).1 why rfl,fun h => False.elim h⟩

theorem residual (m : Mutex.Machine) (q : Mutex.Start) (steps : Nat) :
    After m (Tasks.initial 10 q) (JobSafe m) ↔
      Duty m (advance m steps (Clock.pool q) q) := by
  obtain ⟨_,_,_,path⟩ := forced (m := m) steps .start (Rounds.soloFirst q)
  exact (Startup.shift (good := JobSafe m) path
    (fun _ y go => ⟨by simp,fun _ same => by cases same; exact ⟨y,go⟩⟩)).trans terminal

#print axioms failed
#print axioms forced
#print axioms terminal
#print axioms residual
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
