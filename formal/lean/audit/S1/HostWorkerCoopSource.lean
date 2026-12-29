import HostWorkerCoopAccept

/-! Preserve the short-clock refusal, even at arbitrarily large
    control bounds. For a search from the initial entry, bind the
    successful all-schedules execution to the checked source record. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

variable {cap listener : Nat}

theorem Rechecked.prior (h : Rechecked bs a minimum slice b d ks n cap listener p q big t) :
    let model := activeAt p a minimum slice b
    ∃ u, Trace p b d model (fresh q) ks u ∧ ∀ j, Tree.finish p b d model j u = false := by
  intro model
  obtain ⟨u,_,trace,_,_,plan,v,run,i,tag,w,_,live,miss,_⟩ := h.original
  have renewed := Signal.rules h.entry
  have old : ListenerRules p b model := Configured.combinedRules renewed.code renewed.entry
  have paid := (trace.paid old (initial p b q)).1
  refine ⟨u,trace,?_⟩
  intro j
  cases eq : Tree.finish p b d model j u with
  | false => rfl
  | true =>
    have ready := (Tree.covered boundOrigin old paid eq run.replay).2
    have yes := ready.1 i tag w live
    rw [miss] at yes
    contradiction

theorem afterPrefix (ok : search bs a minimum slice b d ks n cap listener = some (p,q,big,t)) :
    let model := activeAt p a minimum slice big
    let high := atStep d listener
    Raw.decodeAll bs = some p ∧ a.fid = 10 ∧ Constructor.Entry.Dispatch.start p a = .handoff q ∧
      Trace p big high model (fresh q) ks t ∧ Complete p big high model t n := by
  have h := rechecked ok
  exact onBytes h.entry h.closed

theorem initialRun (ok : search bs a minimum slice b d [] n cap listener = some (p,q,big,t)) :
    (∀ j, Tree.finish p b d (activeAt p a minimum slice b) j (fresh q) = false) ∧
    Execution bs p a q big (atStep d listener) (activeAt p a minimum slice big) n := by
  have h := rechecked ok
  obtain ⟨_,trace,fail⟩ := h.prior
  cases trace
  exact ⟨fail,execution h.entry h.closed⟩

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows ServiceRows.Discharged.Binding

theorem source {observer : List UInt8} {doc : QuestionText.Document}
    {packet : Packet} {ls : List Ukehi.Line}
    (paired : QuestionText.pair bs observer .parent = some (doc,p,packet,ls))
    (ok : search bs a minimum slice b d [] n cap listener = some (p,q,big,t)) :
    (∀ other, QuestionText.Represents observer other ↔ other = doc) ∧
    QuestionText.Evidence bs .parent p packet doc.inventory ls doc.printed ∧
    Execution bs p a q big (atStep d listener) (activeAt p a minimum slice big) n := by
  have h := rechecked ok
  exact observed paired h.entry h.closed

#print axioms Rechecked.prior
#print axioms afterPrefix
#print axioms initialRun
#print axioms source
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
