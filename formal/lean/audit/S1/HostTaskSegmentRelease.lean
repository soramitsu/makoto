import HostTaskSegmentSuffix

/-! At a replayed checkpoint, a closed result covers every
    subsequent interleaving. A negative prefix at that checkpoint
    refutes the original task-table driver from its decoded entry. -/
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

open Listener.Configured (activeAt)
open Mutex.Accept.Continuous.Signal (boundOrigin)
variable {a : HostBox.Request emptyObs} {ds : List (Nat × Bool)} {minimum slice : Nat}

theorem fromBytes (hit : Configured.replay bs a minimum slice b ds = some (p,q,r)) :
    let base := activeAt p a minimum slice b
    Raw.decodeAll bs = some p ∧ a.fid = 10 ∧
      Constructor.Entry.Dispatch.start p a = .handoff q ∧
      Tasks.Reachable base (Tasks.initial 10 q) (.running r) ∧
      (Coverage.Transcript.Startup.Offset.Alone.Safe base (.running r) ↔
        ∀ k, Segments.test p b base k r = true) := by
  obtain ⟨dec,id,start,reach,_,es,path,_⟩ := Configured.replayed hit
  have code : Mutex.Accept.Continuous.Duration.layout p = true ∧ clearEntry p = true := by
    simp only [Configured.replay,EchoLock.decodeExact,dec,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at hit
    exact ⟨hit.choose_spec.1.1.2,hit.choose_spec.1.2⟩
  exact ⟨dec,id,start,reach,fromHere boundOrigin (Configured.combinedRules code.1 code.2)
    (Single.start q) path⟩

theorem afterPrefix (hit : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (ok : decideEnd p b (activeAt p a minimum slice b) n r = true) :
    Coverage.Transcript.Startup.Offset.Alone.Safe (activeAt p a minimum slice b) (.running r) :=
  (fromBytes hit).2.2.2.2.mpr (finishes ok)

theorem failsFromEntry (hit : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (bad : Segments.test p b (activeAt p a minimum slice b) n r = false) :
    ¬ Coverage.Transcript.Startup.Offset.Alone.Safe (activeAt p a minimum slice b)
      (Tasks.initial 10 q) := by
  intro safe
  obtain ⟨_,_,_,reach,checked⟩ := fromBytes hit
  exact Bool.false_ne_true (bad.symm.trans (checked.mp
    (Coverage.Transcript.Startup.later reach safe) n))


#print axioms fromBytes
#print axioms afterPrefix
#print axioms failsFromEntry
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
