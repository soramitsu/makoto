import HostCellRelayCommute

/-! Compose the checked parent and continuous worker actions after
    launch. At these boundaries the worker holds the mutex in slot 1.
    Both parent continuations have an empty slot there. The worker
    has its own supplied capacity. The parent retains its fixed limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table Act)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Nested.After
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {k : List (Raw.Frame Raw.Window)} {a u : Table} {w : Start}

def mixed (p : Schema.Program) (b : Raw.Budget) : Mutex.Machine :=
  {PostCount.machine p with dispatch := fun q =>
    if (q.aux 1).isSome then Continuous.Rounds.action p b q else (PostCount.machine p).dispatch q}

private theorem transfer {m m' : Mutex.Machine} {i tag : Nat} {act : Act} {out : Choices.State}
    (same : m.wrap = m'.wrap) (fire : Tasks.Fire m a i tag act out) :
    Tasks.Fire m' a i tag act out := by
  cases fire with
  | next => exact .next
  | host ok => exact .host ok
  | fault => exact .fault
  | exit main => exact .exit main
  | finish worker => exact .finish worker
  | spawnNo => exact .spawnNo
  | spawnYes => exact .spawnYes
  | join done => exact .join done
  | newCell => exact .newCell
  | intoInner found => exact .intoInner found
  | withLock found ran => exact .withLock found ran
  | lockFault found ran => exact .lockFault found ran
  | atomic found => rw [same]; exact .atomic found

theorem selection {m m' : Mutex.Machine} {i tag : Nat}
    (live : a.tasks.read i = some (.live tag w))
    (dispatch : m.dispatch w = m'.dispatch w) (same : m.wrap = m'.wrap) (out : Choices.State) :
    Choices.Chosen m a i out ↔ Choices.Chosen m' a i out := by
  constructor
  · rintro ⟨_,_,read,fire⟩
    cases Option.some.inj (read.symm.trans live)
    exact ⟨tag,w,live,dispatch ▸ (transfer same fire)⟩
  · rintro ⟨_,_,read,fire⟩
    cases Option.some.inj (read.symm.trans live)
    exact ⟨tag,w,live,dispatch.symm ▸ (transfer same.symm fire)⟩

theorem worker (ready : Guarded p f k cells w)
    (live : a.tasks.read 2 = some (.live 14 w))
    (ok : Continuous.Rounds.next p b a = some u) (out : Choices.State) :
    Choices.Chosen (mixed p b) a 2 out ↔ out = .running u := by
  have same : (mixed p b).dispatch w = (Continuous.Rounds.model p b).dispatch w := by
    rw [mixed,Continuous.Rounds.model]
    simp only [ready.held]
    rfl
  exact (selection live same rfl out).trans ((Continuous.Rounds.turn ok).actual out)

structure Selected (p : Schema.Program) (b : Raw.Budget) (n : Nat) (a u : Table) : Prop where
  actual : ∀ out, Continuous.Rounds.Selected (mixed p b) n a out ↔ out = .running u
  extend : ∀ s, Tasks.Reachable (mixed p b) s (.running a) →
    Tasks.Reachable (mixed p b) s (.running u)

theorem workers (current : Outcome p f k cells b a)
    (ok : Continuous.Rounds.trace p b n a = some u) : Selected p b n a u := by
  induction n generalizing a with
  | zero =>
    cases ok
    exact ⟨fun _ => Iff.rfl,fun _ h => h⟩
  | succ n ih =>
    rw [Continuous.Rounds.trace] at ok
    obtain ⟨v,go,rest⟩ := Option.bind_eq_some_iff.mp ok
    rcases current with ⟨q,live,ready⟩|⟨done,_⟩
    · have first := worker ready live go
      have tail := ih (turn ready live go) rest
      constructor
      · intro out
        cases n with
        | zero => cases rest; exact first out
        | succ n =>
          rw [Continuous.Rounds.Selected]
          constructor
          · rintro ⟨r,fire,left⟩
            cases (first _).mp fire
            exact (tail.actual _).mp left
          · rintro rfl
            exact ⟨v,(first _).mpr rfl,(tail.actual _).mpr rfl⟩
      · intro s before
        obtain ⟨_,_,read,fire⟩ := (first _).mpr rfl
        exact tail.extend _ (.step before (.schedule read fire))
    rw [(Continuous.Rounds.finish done).1] at go
    contradiction

#print axioms selection
#print axioms worker
#print axioms workers
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
