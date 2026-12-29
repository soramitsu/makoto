import HostCellRelayEvery

/-! The inspected transcript covers the initial program, either
    allocation denial and both replies at the task fork. Every pool
    with any additional task is reached from the verified grant. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open Constructor Constructor.Entry
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {o : Heap.Oracle} {m : Mutex.Machine}
    {tape replies : Race.Tape} {chain : Mutex.Chain} {bs : List UInt8}
    {c : Raw.Config Raw.Window} {t : Store} {x y : Point} {n k : Nat}
    {launch z child w : Start} {decl : Func} {deny accept : Post.Config}

variable {body : EchoStart.Body} {sp : Span} {report : Transcript.Report emptyObs}

theorem granted [Meaning] (dec : Decision.inspect bs = some (p,chain))
    (ok : Constructor.Echo.check p chain = true) (verified : Prefix.verified p = true)
    (checked : Decision.Checked p chain launch z child decl deny accept)
    (admitted : Admitted p z child w decl body sp)
    (complete : Transcript.CompleteRun p chain f c t o replies)
    (one : o 0 = true) (two : o 1 = true) :
    StagedGrant p f c t o replies chain launch z child w accept := by
  intro m tape a r u start
  have fixed := fork (m := m) (tape := tape) dec ok checked complete one two
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,accepted⟩ := checked.granted
  obtain ⟨_,_,_,_,_,_,_,rows⟩ := Choices.exhaustive input fn one two refused accepted
    (Race.service p (Prefix.action p) tape)
  have entries := orders dec verified checked admitted one two tape
  have pair := entries id (by decide)
  refine ⟨visits fixed rows pair.1 pair.2,?_⟩
  intro name different
  obtain ⟨left,right⟩ := entries name different
  exact ⟨left,right,fun _ _ => every fixed (by trivial) Choices.incomingOnly.2 rows left.2.2.2.2⟩

def Starts (p : Schema.Program) (f : Func) (c : Raw.Config Raw.Window)
    (t : Store) (o : Heap.Oracle) (replies : Race.Tape) (chain : Mutex.Chain)
    (launch z child w : Start) (accept : Post.Config) : Prop :=
  if o 0 && o 1 then StagedGrant p f c t o replies chain launch z child w accept
  else ∀ m tape n x, Joined.Path (flow p f o m tape) (initial f c t o replies) n x →
    Alone x ∧ n ≤ (if o 0 then 38 else 35)

theorem fromBytes (inspected : Transcript.inspected bs = some (p,chain,report)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    Transcript.Related report (inputsAt 1) ∧ (∃ model, Follows p model) ∧
    ∃ launch z child w decl body sp accept, Admitted p z child w decl body sp ∧
      ∀ model, Follows p model → @Joined.Ordinary model p ∧
        ∃ f c t, @Joined.Execution model p chain f c t ∧
        ∀ replies, Transcript.Related report replies → ∀ o,
          Transcript.CompleteRun p chain f c t o replies ∧
          @Transcript.Deadline model p f c t o replies ∧
          Starts p f c t o replies chain launch z child w accept := by
  obtain ⟨same,release,standard,existsModel,all⟩ := Transcript.scheduledEntry inspected
  obtain ⟨entry,_⟩ := Transcript.inspectSound inspected
  simp only [qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at entry
  obtain ⟨_,_,⟨_,_,accepted,_,_,rfl,rfl⟩,_,ok,rfl,rfl⟩ := entry
  obtain ⟨dec,_,verified,_⟩ := Joined.extract accepted
  obtain ⟨_,launch,z,child,decl,deny,accept,checked,_⟩ := Decision.inspectSound dec
  refine ⟨same,release,standard,existsModel,?_⟩
  obtain ⟨meaning,_⟩ := existsModel
  obtain ⟨w,body,sp,admitted⟩ := @admit _ _ _ _ _ _ _ _ meaning checked
  refine ⟨launch,z,child,w,decl,body,sp,accept,admitted,?_⟩
  intro model law
  letI : Meaning := model
  obtain ⟨ordinary,f,c,t,execution,runs⟩ := all model law
  refine ⟨ordinary,f,c,t,execution,?_⟩
  intro replies matching o
  obtain ⟨actual,deadline⟩ := runs replies matching o
  refine ⟨actual,deadline,?_⟩
  unfold Starts
  split
  · rename_i both
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
    exact granted dec ok verified checked admitted actual one two
  · rename_i no
    exact fun _ _ _ _ => denied dec ok actual (Bool.eq_false_iff.mpr no)

#print axioms granted
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Origin
