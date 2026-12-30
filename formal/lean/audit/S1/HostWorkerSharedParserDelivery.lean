import HostWorkerSharedCall

/-! Run the nested parser on the actual delivery at the 64-tick
    worker budget. No replacement of the child reply or starting
    worker frame is needed for either first scheduling order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs root)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Positive (Suspended park pending)
variable {p : Schema.Program} {f g frame sender : Func} {decl : Out}
    {x y : Int} {z q w : Start} {t : Store} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {code : Raw.Block} {bs : List UInt8} {s : Suspended}
open Constructor.Entry.Dispatch.Rules.Levels Coverage
variable {a : HostBox.Request emptyObs} {setup : Clock.Setup} {d : Clock.Delivery}

theorem frameOK (ok : inspect bs = some p) (verified : EchoFrameInput.verified bs = true) :
    frameChecked p = true := by
  obtain ⟨u,read,tests⟩ := (Option.any_eq_true ..).mp verified
  have decoded : Raw.decodeAll bs = some u := by
    simpa only [EchoModel.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  have eq := ((inspected ok).1 u).mp (Raw.represents decoded)
  subst u
  obtain ⟨frame,slot,check⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp tests).1
  exact (Option.any_eq_true ..).mpr ⟨frame,slot,(Bool.and_eq_true_iff.mp check).1⟩

def ServiceStep [Meaning] (p : Schema.Program) (setup : Clock.Setup) (d : Clock.Delivery) :=
  let child := provisionedChild root.budget d
  ∃ x f decl g body, Relay.Entry.Socket.descriptor setup.launch = some x ∧
    Prefix p f g decl body root.budget x 0 d.issued child d.service ∧
    if 0 < (d.issued.data.host.tape 0 (request x)).val.status then
      ∃ frame inner code t s, Parsing p root.budget x 0 child d.service body frame inner code t ∧
        parse p root.budget child = some s ∧ Outcome p d.service x body inner t s
    else parse p root.budget child = none ∧
      ∃ t, Completion p body root.budget x 0 child d.service t

theorem parserDelivery [Meaning] (ok : inspect bs = some p)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (sent : Clock.delivery bs a root.budget = some (p,setup,d)) {n : Nat} (paid : 64 ≤ n) :
    let m := Clock.checkedMachine p (Constructor.Entry.recap a n) root.budget
    Tasks.Reachable m (Tasks.initial (Constructor.Entry.recap a n).fid setup.initial)
        (.running (d.both setup)) ∧
      (∀ v, Tasks.Step m (.running (d.fork setup)) v → Tasks.Step m v (.running (d.both setup))) ∧
      Choices.Pair (d.both setup) d.parent d.service ∧ (d.both setup).cells = setup.table.cells ∧
      ServiceStep p setup d := by
  obtain ⟨reach,join,pair,cells,⟨x,f,decl,g,body,socket,path,question⟩⟩ :=
    firstReadScheduled ok (frameOK ok verified) sent (by decide) (by decide) paid
  refine ⟨reach,join,pair,cells,x,f,decl,g,body,socket,path,?_⟩
  split at question
  next yes =>
    rw [if_pos yes]
    obtain ⟨frame,inner,code,t,parsed⟩ := question
    obtain ⟨s,call,out⟩ := checkedCall (inspected ok).1 verified localOK path parsed
    exact ⟨_,_,_,_,s,parsed,call,out⟩
  next no =>
    rw [if_neg no]
    exact ⟨question.1,question.2 (by decide)⟩

#print axioms frameOK
#print axioms parserDelivery
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
