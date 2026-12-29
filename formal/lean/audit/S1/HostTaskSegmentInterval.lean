import HostTaskSegmentWorkers

/-! Enumerate all stopping points, including the empty interval.
    The list only follows successful worker turns. Every point still
    needs the progress, absence of faults and parent renewal checks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

def tables (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) :
    Nat → Mutex.Table → List Mutex.Table
  | 0,r => [r]
  | n+1,r => r :: ((choices p b m r).flatMap (tables p b m n))

def Between (m : Mutex.Machine) (r : Mutex.Table) (n : Nat) (t : Mutex.Table) :=
  ∃ ys, Log m r ys t ∧ (ys.map Prod.fst).count 1 = 0 ∧ ys.length ≤ n

theorem rest (m : Mutex.Machine) (r : Mutex.Table) (n : Nat) : Between m r n r :=
  ⟨[],.start,rfl,Nat.zero_le _⟩

theorem allListed (origin : Origins p b m) (hit : t ∈ tables p b m n r) :
    Between m r n t := by
  induction n generalizing r with
  | zero =>
    simp only [tables,List.mem_singleton] at hit
    subst t
    exact rest _ _ _
  | succ n ih =>
    rw [tables,List.mem_cons,List.mem_flatMap] at hit
    rcases hit with rfl|⟨v,first,more⟩
    · exact rest _ _ _
    obtain ⟨i,g,w,other,live,fire⟩ := listed origin first
    obtain ⟨ys,log,quiet,lim⟩ := ih more
    have one : Log m r [(i,m.dispatch w)] v := .record .start live fire
    refine ⟨_,one.thenRun log,?_,?_⟩
    · simp [quiet,other]
    simp [lim]

theorem append {s : Mutex.Table} (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single u) (prior : Log m u xs r)
    (first : t ∈ tables p b m n r) (turn : Worker m t s) :
    s ∈ tables p b m (n+1) r := by
  induction n generalizing r xs with
  | zero =>
    simp only [tables,List.mem_singleton] at first
    subst t
    rw [tables,List.mem_cons,List.mem_flatMap]
    exact .inr ⟨s,(exhaustive origin law (law.track one prior)).mpr turn,by simp [tables]⟩
  | succ n ih =>
    rw [tables,List.mem_cons,List.mem_flatMap] at first ⊢
    rcases first with rfl|⟨z,go,more⟩
    · exact .inr ⟨s,(exhaustive origin law (law.track one prior)).mpr turn,
        by simp [tables]⟩
    obtain ⟨i,g,w,_,live,fire⟩ := listed origin go
    exact .inr ⟨z,go,ih (.record prior live fire) more⟩


#print axioms rest
#print axioms allListed
#print axioms append
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
