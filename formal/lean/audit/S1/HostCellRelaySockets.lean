import HostCellRelayAccepted
import HostCellEntryPublishedBytes

/-! Feed the exact published parent to the checked accept path.
    Any matching observation stream is covered. A refused constructor
    still exits with the original source postcondition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

open EchoParent
open Constructor.Entry
variable {out : Out} {g : Func} {body : EchoStart.Body} {sp : Span}
    {bs : List UInt8} {reply : Reply} {report : Constructor.Entry.Transcript.Report emptyObs}
    {c : Raw.Config Raw.Window} {t : Store} {replies : Race.Tape}

def Reached [Meaning] (p : Schema.Program) (s : Mutex.Chain) (report : Transcript.Report emptyObs)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) (out : Out)
    (g : Func) (body : EchoStart.Body) (rs : Race.Tape) (xs : List Nat)
    (u : Start) (reply : Reply) (replies : Race.Tape) (o : Heap.Oracle) :=
  let log := Suffix.seen root.budget p f xs (later (s.success grant) rs)
  let tail := Suffix.left report log replies
  if o 0 && o 1 then
    ∀ m tape, ∃ r q,
      Joined.Fixed (Origin.flow p f o m tape) 38 (Origin.initial f c t o replies) (Origin.pool r) ∧
      Choices.Solo r q ∧ r.cells = (s.finished o).cells ∧ r.tasks.next = 2 ∧
      Covered p f out g body q (later u tail) xs log (Changed tail reply)
  else ∀ store, Promises p f [] store (number 2 .U8)

theorem reached [Meaning] (ready : Mutex.Ready p s) (checked : Launch.inspect p = some (f,out))
    (point : EchoStart.Worker p g body sp)
    (ok : scan p f n (later (s.success grant) rs) = some (xs,u,reply))
    (pub : Transcript.Published p s report f c t o replies)
    (denied : (o 0 && o 1) = false → ∀ store, Promises p f [] store (number 2 .U8))
    (matching : agrees (unused replies report.log)
      (Suffix.seen root.budget p f xs (later (s.success grant) rs))) :
    Reached p s report f c t out g body rs xs u reply replies o := by
  unfold Reached
  dsimp only
  split
  · rename_i both
    intro m tape
    have prior := pub.2.2 m tape
    simp only [both,ite_true,Mutex.Accept.same ready o] at prior
    obtain ⟨r,first,solo,cells,size⟩ := prior
    exact ⟨r,_,first,solo,cells,size,(replacement ready checked point ok).2.2.2 _ matching⟩
  exact denied (Bool.eq_false_iff.mpr (by assumption))

theorem fromBytes (inspected : Transcript.inspected bs = some (p,s,report)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Joined.Ordinary model p ∧
      ∃ f c t out g body sp, @Joined.Execution model p s f c t ∧
        Launch.inspect p = some (f,out) ∧ EchoStart.Worker p g body sp ∧
        ∀ rs n xs u reply, scan p f n (later (s.success grant) rs) = some (xs,u,reply) →
          let log := Suffix.seen root.budget p f xs (later (s.success grant) rs)
          (∀ tail, ∃ replies, Suffix.matching report log replies ∧
            Suffix.left report log replies = tail) ∧
          ∀ replies, Suffix.matching report log replies → ∀ o,
            @Reached model p s report f c t out g body rs xs u reply replies o := by
  obtain ⟨unique,release,supply,model,all⟩ := Transcript.publicationFromBytes inspected
  obtain ⟨entry,_⟩ := Transcript.inspectSound inspected
  simp only [Constructor.Entry.qualify,Joined.timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at entry
  obtain ⟨_,_,⟨_,_,accepted,_,_,rfl,rfl⟩,_,_,rfl,rfl⟩ := entry
  have dec := (Joined.extract accepted).1
  have ready := Mutex.joined (Joined.assembled dec)
  obtain ⟨_,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound dec
  obtain ⟨_,out,fn⟩ := checked.launchFn
  obtain ⟨g,_,_,body,sp,_,_,point⟩ := EchoHandoff.verified checked.handoff
  refine ⟨unique,release,model,?_⟩
  intro meaning law
  letI : Meaning := meaning
  obtain ⟨ordinary,f,c,t,execution,fromEntry⟩ := all meaning law
  have agree := fn
  simp only [Launch.inspect,execution.contract.slot,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at agree
  obtain ⟨_,_,sent,_,rfl,rfl⟩ := agree
  refine ⟨ordinary,f,c,t,sent,g,body,sp,execution,fn,point.worker,?_⟩
  intro rs n xs u reply ok log
  constructor
  · intro tail
    obtain ⟨after,next,last⟩ :=
      Transcript.suffix (Suffix.allowed (replacement ready fn point.worker ok).1) tail
    obtain ⟨replies,first,rest⟩ := supply after
    exact ⟨replies,⟨first,by rw [rest]; exact next⟩,by rw [Suffix.left,rest]; exact last⟩
  intro replies matching o
  obtain ⟨pub,no⟩ := fromEntry replies matching.1 o
  exact reached ready fn point.worker ok pub no matching.2

#print axioms reached
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
