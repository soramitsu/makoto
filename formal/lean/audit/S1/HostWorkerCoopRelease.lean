import HostWorkerCoopQualify

/-! Relate the unified result to the closed joint check. The full
    execution and observer conclusions require the empty prefix.
    A nonempty prefix covers only schedules extending those choices. -/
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

theorem verified
    (ok : qualify bs a minimum slice b d ks n cap listener = some (p,q,big,high,t)) :
    Extension b big ∧ Extension d high ∧ big.steps ≤ cap ∧ high.steps ≤ listener ∧
    Signal.check bs a minimum slice big high ks = some (p,q,t) ∧
    Tree.finish p big high (activeAt p a minimum slice big) n t = true := by
  obtain ⟨fits,le,old|raised⟩ := route ok
  · obtain ⟨rfl,rfl,entry,valid⟩ := old
    exact ⟨⟨Nat.le_refl _,rfl⟩,⟨Nat.le_refl _,rfl⟩,fits,le,entry,valid⟩
  obtain ⟨rfl,searchOK⟩ := raised
  have checked := rechecked searchOK
  exact ⟨checked.depth,checked.clock,checked.ceiling,Nat.le_refl _,checked.entry,checked.closed⟩

theorem suffix
    (ok : qualify bs a minimum slice b d ks n cap listener = some (p,q,big,high,t)) :
    let model := activeAt p a minimum slice big
    Raw.decodeAll bs = some p ∧ a.fid = 10 ∧ Constructor.Entry.Dispatch.start p a = .handoff q ∧
      Trace p big high model (fresh q) ks t ∧ Complete p big high model t n := by
  obtain ⟨_,_,_,_,entry,done⟩ := verified ok
  exact onBytes entry done

theorem release
    (ok : qualify bs a minimum slice b d [] n cap listener = some (p,q,big,high,t)) :
    Execution bs p a q big high (activeAt p a minimum slice big) n := by
  obtain ⟨_,_,_,_,entry,done⟩ := verified ok
  exact execution entry done

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows ServiceRows.Discharged.Binding

theorem documented {observer : List UInt8} {doc : QuestionText.Document}
    {packet : Packet} {ls : List Ukehi.Line}
    (paired : QuestionText.pair bs observer .parent = some (doc,p,packet,ls))
    (ok : qualify bs a minimum slice b d [] n cap listener = some (p,q,big,high,t)) :
    (∀ other, QuestionText.Represents observer other ↔ other = doc) ∧
    QuestionText.Evidence bs .parent p packet doc.inventory ls doc.printed ∧
    Execution bs p a q big high (activeAt p a minimum slice big) n := by
  obtain ⟨_,_,_,_,entry,done⟩ := verified ok
  exact observed paired entry done

#print axioms verified
#print axioms suffix
#print axioms release
#print axioms documented
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
