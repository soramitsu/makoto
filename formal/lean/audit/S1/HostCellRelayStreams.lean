import HostCellRelayUnread

/-! Inspect the original bytes and start the staged task semantics
    with the replacement replies. The initial setup, the accept
    request and all subsequent task selections have one time bound.
    The worker receives the unread parent suffix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {s : Mutex.Chain} {header launch z child w : Start} {o : Heap.Oracle}
    {tape : Race.Tape}
variable {decl : Func} {deny accept : Post.Config} {body : EchoStart.Body} {sp : Span}
    {bs : List UInt8}

variable {p : Schema.Program} {f : Func}
variable {c : Raw.Config Raw.Window} {t : Store} {report : Transcript.Report emptyObs}
    {machine : Mutex.Machine} {replies : Race.Tape}

theorem branches [Meaning] (dec : Decision.inspect bs = some (p,s))
    (verified : Prefix.verified p = true)
    (input : Mutex.Accept.inspect p = some (s,header,launch,z,child))
    (slot : p.fns[10]? = some f)
    (checked : Decision.Checked p s launch z child decl deny accept)
    (admitted : Admitted p z child w decl body sp)
    (base : ∀ m tape, Bounded p f c t o m tape)
    (pub : Transcript.Published p s report f c t o replies)
    (whenGranted : (o 0 && o 1) = true →
      agrees (unused replies report.log) (route p f (s.success grant) header)) :
    Transcript.Deadline p f c t o replies ∧
      Branch p s o f c t replies (left report (route p f (s.success grant) header) replies)
        launch z child accept decl body sp := by
  unfold Branch
  split
  · rename_i both
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨_,_,fn⟩ := checked.launchFn
    have schedule := Mutex.Accept.scheduled input fn one two
    let log := route p f (s.success grant) header
    obtain ⟨v,admit,tail⟩ := delivered schedule fn admitted (left report log replies)
    have run := runs dec verified schedule checked admit both
      (fun _ _ => fixed input slot pub both (whenGranted both))
    exact ⟨Transcript.fromFinishes base (fun m tape => (run m tape).1),v,admit,tail,run⟩
  · rename_i no
    have refused := Bool.eq_false_iff.mpr no
    exact ⟨Transcript.fromFinishes base (fun _ _ => (denial pub refused).1),
      fun _ _ => (denial pub refused).2⟩

theorem fromBytes (ok : Transcript.inspected bs = some (p,s,report)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∃ header launch z child w decl body sp accept,
      Mutex.Accept.inspect p = some (s,header,launch,z,child) ∧
      Admitted p z child w decl body sp ∧
      ∀ model, Follows p model → @Joined.Ordinary model p ∧
        ∃ f c t, @Joined.Execution model p s f c t ∧
        let log := route p f (s.success grant) header
        (∀ tail, ∃ replies, matching report log replies ∧ left report log replies = tail) ∧
        ∀ replies, agrees replies report.log → ∀ o,
          Transcript.Published p s report f c t o replies ∧
          (((o 0 && o 1) = true → agrees (unused replies report.log) log) →
            @Transcript.Deadline model p f c t o replies ∧
            Branch p s o f c t replies (left report log replies) launch z child accept decl body sp) := by
  obtain ⟨entry,listener⟩ := Transcript.inspectSound ok
  obtain ⟨same,release,existsModel,all⟩ := Constructor.Entry.release entry
  simp only [qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at entry
  obtain ⟨_,_,⟨_,_,accepted,_,_,rfl,rfl⟩,_,_,rfl,rfl⟩ := entry
  obtain ⟨dec,_,verified,_⟩ := Joined.extract accepted
  obtain ⟨_,launch,z,child,decl,deny,accept,checked,_⟩ := Decision.inspectSound dec
  obtain ⟨header,input⟩ := checked.inspect
  refine ⟨same,release,existsModel,?_⟩
  obtain ⟨meaning,_⟩ := existsModel
  obtain ⟨w,body,sp,admitted⟩ := @admit _ _ _ _ _ _ _ _ meaning checked
  refine ⟨header,launch,z,child,w,decl,body,sp,accept,input,admitted,?_⟩
  intro model law
  letI : Meaning := model
  obtain ⟨ordinary,f,c,t,execution,base⟩ := all model law
  have main := execution.contract
  refine ⟨ordinary,f,c,t,execution,arbitrary input main.slot listener,?_⟩
  intro replies observed o
  have pub := Transcript.publication ok observed main.slot main.first main.frame o
  exact ⟨pub,branches dec verified input main.slot checked admitted (base o).2 pub⟩

#print axioms branches
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
