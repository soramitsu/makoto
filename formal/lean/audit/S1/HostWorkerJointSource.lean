import HostWorkerJointCertificate

/-! Use the actual opening from decoded bytes. The initial name
    inventory, allocation flow, observer document and every reached
    task table refer to the same checked program. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster freshPool)
open Mutex.Accept.Continuous.Duration (ListenerRules)
variable {m : Mutex.Machine} {s t u : Joint} {w : Start} {d : Raw.Budget}
    {k : Choice} {ks : List Choice} {xs : List Nat}
    {minimum slice : Nat} {a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows ServiceRows.Discharged.Binding

structure Execution (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs)
    (w : Start) (b d : Raw.Budget) (m : Mutex.Machine) (n : Nat) : Prop where
  programExact : ∀ q, Raw.Represents bs q ↔ q = p
  key : a.fid = 10
  opening : ∃ f c t, Constructor.Entry.Opening p a w f c t ∧
      BoxOracle.Flow a.oracle (HostBox.box (HostBox.start a f t)) (HostBox.box w.data)
  stock : 0 < w.data.stock.length
  schedules : Complete p b d m (fresh w) n
  faults : ∀ ks t, Trace p b d m (fresh w) ks t → Explained p b d m t

theorem execution (hit : Signal.check bs a minimum slice b d [] = some (p,w,s))
    (ok : finish p b d (Configured.activeAt p a minimum slice b) n s = true) :
    Execution bs p a w b d (Configured.activeAt p a minimum slice b) n := by
  obtain ⟨dec,id,handoff,closed,errors⟩ := checkedEntry hit ok
  obtain ⟨f,c,t,opened⟩ := Constructor.Entry.Dispatch.handoff.mp handoff
  exact ⟨Raw.uniqueAt dec,id,⟨f,c,t,opened,opened.issued.1⟩,opened.issued.2.1,
    closed,fun plan v trace => (errors plan v trace).1⟩

theorem observed {observer : List UInt8} {doc : QuestionText.Document}
    {packet : Packet} {ls : List Ukehi.Line}
    (paired : QuestionText.pair bs observer .parent = some (doc,p,packet,ls))
    (hit : Signal.check bs a minimum slice b d [] = some (p,w,s))
    (ok : finish p b d (Configured.activeAt p a minimum slice b) n s = true) :
    (∀ other, QuestionText.Represents observer other ↔ other = doc) ∧
    QuestionText.Evidence bs .parent p packet doc.inventory ls doc.printed ∧
    Execution bs p a w b d (Configured.activeAt p a minimum slice b) n := by
  obtain ⟨exactDoc,verified⟩ := QuestionText.certified paired
  exact ⟨exactDoc,verified,execution hit ok⟩


#print axioms execution
#print axioms observed
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
