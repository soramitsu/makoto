import HostTaskRetryWrapped
import HostMixedProgress

/-! Remove every finite prefix of checked retries. If the listener
    only retries, progress follows at every reachable state without
    a fairness assumption. A grant or missing path leaves its real
    scheduler continuation to prove. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Mutex.Accept.Choices (Solo)

inductive Polls (read : Reader) (r : Mutex.Table) (q : Start) : Mutex.Table → Start → Prop
  | here : Polls read r q r q
  | next {t : Mutex.Table} {w v : Start} {x : Int} (before : Polls read r q t w)
      (retry : read w = some (true,v,x)) : Polls read r q (t.resume 1 10 v) v

variable {read : Reader} {m : Mutex.Machine} {r t : Mutex.Table} {w : Start}

def Leaves (m : Mutex.Machine) (read : Reader) (r : Mutex.Table) (q : Start) : Prop :=
  ∀ t w, Polls read r q t w →
    match read w with
    | some (true,_,_) => True
    | some (false,v,_) => After m (.running (t.resume 1 10 v)) (JobSafe m)
    | none => After m (.running t) (JobSafe m)

theorem Polls.reached (poll : Polls read r q t w) (moves : Moves read m) (alone : Solo r q) :
    Solo t w ∧ Tasks.Reachable m (.running r) (.running t) := by
  induction poll with
  | here => exact ⟨alone,.refl⟩
  | @next a h v x _ retry ih =>
    exact ⟨ih.1.resume v,.step ih.2 ((ih.1.go (moves retry) _).mpr rfl)⟩

theorem sufficient (moves : Moves read m) (alone : Solo r q) (keep : Leaves m read r q)
    {z : Choices.State} (path : Tasks.Reachable m (.running r) z) :
    After m z (JobSafe m) ∨ ∃ t w, z = .running t ∧ Polls read r q t w := by
  induction path with
  | refl => exact .inr ⟨r,q,rfl,.here⟩
  | step _ step ih =>
    rcases ih with safe|⟨t,w,rfl,poll⟩
    · exact .inl (later (.step .refl step) safe)
    have left := keep t w poll
    cases got : read w with
    | none =>
      rw [got] at left
      exact .inl (later (.step .refl step) left)
    | some triple =>
      obtain ⟨again,v,x⟩ := triple
      have live := (poll.reached moves alone).1
      cases (live.go (moves got) _).mp step
      cases again with
      | true => exact .inr ⟨_,_,rfl,.next poll got⟩
      | false => rw [got] at left;exact .inl left

theorem progressIff (moves : Moves read m) (alone : Solo r q) :
    After m (.running r) (JobSafe m) ↔ Leaves m read r q := by
  constructor
  · intro safe t w poll
    obtain ⟨one,path⟩ := poll.reached moves alone
    cases got : read w with
    | none => exact later path safe
    | some triple =>
      obtain ⟨again,v,x⟩ := triple
      cases again with
      | true => trivial
      | false => exact later (.step path ((one.go (moves got) _).mpr rfl)) safe
  intro keep z path
  rcases sufficient (read := read) moves alone keep path with safe|⟨t,w,rfl,poll⟩
  · exact safe _ .refl
  have left := keep t w poll
  cases got : read w with
  | none => rw [got] at left;exact left _ .refl
  | some triple =>
    obtain ⟨again,v,x⟩ := triple
    refine ⟨(fun _ eq => by cases eq),?_⟩
    intro _ eq
    cases eq
    exact ⟨_,(((poll.reached moves alone).1.go (moves got)) _).mpr rfl⟩

theorem persistent (moves : Moves read m) (alone : Solo r q)
    (all : ∀ t w, Polls read r q t w → ∃ v x, read w = some (true,v,x)) :
    After m (.running r) (JobSafe m) := by
  apply (progressIff (read := read) moves alone).mpr
  intro t w seen
  obtain ⟨_,_,retry⟩ := all t w seen
  simp [retry]


#print axioms Polls.reached
#print axioms sufficient
#print axioms progressIff
#print axioms persistent
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
