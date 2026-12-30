import HostTaskRetryService

/-! A successful read of any number of retries determines every
    scheduler choice until the grant. The table is updated through
    the ordinary task relation after each answer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


open Mutex.Accept.Choices (Solo Forced)

def attempts (read : Reader) : Nat → Start → Option (List Int × Start)
  | 0,q => some ([],q)
  | k+1,q => do
    let some (true,w,x) := read q | none
    let (xs,u) ← attempts read k w
    return (x::xs,u)

def Moves (read : Reader) (m : Mutex.Machine) : Prop :=
  ∀ {q again u x}, read q = some (again,u,x) → m.dispatch q = .next u

variable {read : Reader} {m : Mutex.Machine} {k i : Nat}
    {origin r : Mutex.Table} {xs : List Int} {w : Start}

theorem scheduled (valid : Valid p n read) (ok : attempts read k q = some (xs,u))
    (moves : Moves read m)
    (before : Forced m origin i (.running r))
    (alone : Solo r q) :
    xs.length = k ∧ Retries p n q xs u ∧
    ∃ t, Forced m origin (i+k) (.running t) ∧
      Solo t u ∧ t.cells = r.cells ∧ t.tasks.next = r.tasks.next := by
  induction k generalizing q xs r i with
  | zero =>
    cases ok
    exact ⟨rfl,.done _,r,before,alone,rfl,rfl⟩
  | succ k ih =>
    rw [attempts] at ok
    split at ok <;> try contradiction
    rename_i z y next
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨⟨rest,_⟩,tail,rfl,rfl⟩ := ok
    have step := before.step (alone.go (moves next))
    obtain ⟨len,path,t,run,last,cell,task⟩ := ih tail step (alone.resume z)
    rw [show i+1+k = i+(k+1) by omega] at run
    exact ⟨by simp [len],.more (valid next) path,t,run,last,cell,task⟩

theorem delivered (valid : Valid p n read) (ok : attempts read k q = some (xs,u))
    (last : read u = some (false,w,x)) (start : q.ctrl.ticks = 38)
    (moves : Moves read m) (alone : Solo r q) :
    Retries p n q xs u ∧ w.ctrl.ticks = 57 + 10*k ∧ 0 < x ∧ sharedCopy w = true ∧
    ∃ t, Forced m r (k+1) (.running t) ∧
      Solo t w ∧ t.cells = r.cells ∧ t.tasks.next = r.tasks.next := by
  obtain ⟨len,run,t,forced,one,cell,task⟩ :=
    scheduled valid ok moves .start alone
  obtain ⟨time,positive,copy,_⟩ := run.accept start (valid last)
  rw [len] at time
  rw [Nat.zero_add] at forced
  exact ⟨run,time,positive,copy,t.resume 1 10 w,
    forced.step (one.go (moves last)),one.resume w,cell,task⟩


#print axioms scheduled
#print axioms delivered
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
