import HostTaskSegmentProgress

/-! A rejected interval after a real replay excludes scheduler safety
    for this driver and entry. A reported fault additionally exhibits
    a reachable failing state, including its exact fault class. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
open Mutex (Start)
open Mutex.Accept
open Mutex.Accept.Continuous.Signal (Origins)
open Constructor.Entry.Dispatch.Rules.Levels
open Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {m : Mutex.Machine} {r : Mutex.Table}

open Configured (activeAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Continuous.Signal (boundOrigin)
variable {bs : List UInt8} {a : HostBox.Request emptyObs} {ds : List (Nat × Bool)}
    {minimum slice n : Nat} {q : Start} {why : Raw.Full.Fault} {t : Mutex.Table}

def identifies (why : Raw.Full.Fault) : Outcome → Bool
  | .fault f => decide (why = f)
  | _ => false

def reports (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (n : Nat) (r : Mutex.Table) (why : Raw.Full.Fault) :=
  (tables p b m n r).any fun t =>
    (moves p b m t).any fun xs => xs.any (identifies why)

theorem afterReplay
    (hit : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (seen : t ∈ tables p b (activeAt p a minimum slice b) n r) :
    let driver := activeAt p a minimum slice b
    Tasks.Reachable driver (Tasks.initial 10 q) (.running t) ∧
    ∃ xs, moves p b driver t = some xs ∧ ∀ z, z ∈ xs ↔ Tasks.Step driver (.running t) z := by
  intro driver
  have origin : Origins p b driver := boundOrigin
  obtain ⟨_,_,_,_,_,_,prior,_⟩ := Configured.replayed hit
  obtain ⟨_,path,_,_⟩ := allListed origin seen
  have reach : Tasks.Reachable driver (Tasks.initial 10 q) (.running t) :=
    (prior.thenRun path).reachable
  obtain ⟨xs,found⟩ := Search.available (supported (r := t) origin) (List.range t.tasks.next)
  exact ⟨reach,xs,found,fun _ => Search.successors (precise origin) (Search.bounded reach) found⟩

theorem failedInterval
    (hit : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (bad : intervalProgress p b (activeAt p a minimum slice b) n r = false) :
    ¬ Coverage.Transcript.Startup.Offset.Alone.Safe
      (activeAt p a minimum slice b) (Tasks.initial 10 q) := by
  intro safe
  have accepted : intervalProgress p b (activeAt p a minimum slice b) n r = true := by
    apply List.all_eq_true.mpr
    intro t seen
    obtain ⟨reach,_,found,steps⟩ := afterReplay hit seen
    rw [progress,found,Option.any_some,Bool.and_eq_true]
    refine ⟨(active_iff steps).mpr ((safe _ reach).2 _ rfl),(clean_iff steps).mpr ?_⟩
    intro why step
    exact (safe _ (.step reach step)).1 why rfl
  rw [bad] at accepted
  contradiction

theorem reachedFault
    (hit : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (alarm : reports p b (activeAt p a minimum slice b) n r why = true) :
    Raw.decodeAll bs = some p ∧ Constructor.Entry.Dispatch.start p a = .handoff q ∧
    Tasks.Reachable (activeAt p a minimum slice b) (Tasks.initial 10 q) (.fault why) := by
  obtain ⟨t,seen,alarm⟩ := List.any_eq_true.mp alarm
  obtain ⟨reach,_,found,steps⟩ := afterReplay hit seen
  rw [found,Option.any_some] at alarm
  obtain ⟨z,mem,named⟩ := List.any_eq_true.mp alarm
  cases z <;> try contradiction
  have same := of_decide_eq_true named
  cases same
  exact ⟨(Configured.replayed hit).1,(Configured.replayed hit).2.2.1,.step reach ((steps _).mp mem)⟩

#print axioms afterReplay
#print axioms failedInterval
#print axioms reachedFault
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
