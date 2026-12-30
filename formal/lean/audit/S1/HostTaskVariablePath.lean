import HostTaskVariableRead
import HostTaskClockReplay

/-! Represent a discovered path by its individual ordinary
    steps. The last step reaches a retry header or the first
    shared copy. No earlier step can stop discovery. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

def stop (v : Start) := header v || sharedCopy v

inductive Path (p : Schema.Program) (b : Raw.Budget) (f : Func) :
    List Nat → Start → Start → Prop where
  | last {i : Nat} {q v : Start}
      (step : runPathAt b p f [i] q = some v) (done : stop v = true) :
      Path p b f [i] q v
  | more {i : Nat} {xs : List Nat} {q v w : Start}
      (step : runPathAt b p f [i] q = some v) (go : stop v = false)
      (rest : Path p b f xs v w) : Path p b f (i::xs) q w

theorem head (step : runPathAt b p f [i] q = some v) :
    Raw.Full.place Raw.machine q.ctrl.live.stack = i ∧
    (∀ xs, runPathAt b p f (i::xs) q = runPathAt b p f xs v) ∧
    ∀ xs, seen b p f (i::xs) q = asked p q ++ seen b p f xs v := by
  rw [runPathAt] at step
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at step
  obtain ⟨_,⟨⟨site,plain⟩,room⟩,step⟩ := step
  split at step <;> try contradiction
  rename_i d did
  simp only [Option.bind_eq_some_iff,Calls.guarded,runPathAt,Option.some.injEq] at step
  obtain ⟨_,valid,_,keep,rfl⟩ := step
  refine ⟨site,?_,?_⟩
  · intro ys
    rw [runPathAt]
    simp only [site,plain,room,beq_self_eq_true,Bool.not_false,Bool.and_self,
      did,valid,keep,guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  · intro ys
    rw [seen,did]

theorem Path.replay (path : Path p b f xs q v) :
    runPathAt b p f xs q = some v := by
  induction path with
  | last step _ => exact step
  | more step _ _ ih => exact ((head step).2.1 _).trans ih

theorem Path.found (path : Path p b f xs q v) (paid : xs.length ≤ n) :
    discover p b f n q = some xs := by
  induction path generalizing n with
  | last step done =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [discover]
      unfold stop at done
      simp only [(head step).1,step,done,Option.bind_eq_bind,Option.bind_some,ite_true]
      rfl
  | more step go rest ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [discover]
      unfold stop at go
      simp only [(head step).1,step,go,ih (Nat.le_of_succ_le_succ paid),Option.bind_eq_bind,
        Option.bind_some,Bool.false_eq_true,ite_false]
      rfl

theorem scanned (ok : discover p b f n q = some xs) :
    xs.length ≤ n ∧ ∃ v, Path p b f xs q v := by
  induction n generalizing q xs with
  | zero => contradiction
  | succ n ih =>
    rw [discover] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,step,ok⟩ := ok
    split at ok
    next done =>
      cases ok
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),v,.last step done⟩
    next go =>
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,ys,tail,rfl⟩ := ok
      obtain ⟨bound,w,path⟩ := ih tail
      exact ⟨Nat.succ_le_succ bound,w,.more step (Bool.eq_false_iff.mpr go) path⟩

#print axioms head
#print axioms Path.replay
#print axioms Path.found
#print axioms scanned
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
