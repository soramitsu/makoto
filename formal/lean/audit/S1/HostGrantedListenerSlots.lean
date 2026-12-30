import HostGrantedListenerRoute

/-! The waiter option and task result occupy their own slots.
    Neither a pending handle nor a declined launch can hide an
    extra shared wrapper in the scanned frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance.Handles
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}


def Slots (v : Mutex.Start) :=
  v.aux = Mutex.Accept.fixed ∨
    v.aux = setSlot Mutex.Accept.fixed 38 (some (.record 3 []))

theorem retained (slots : Slots v) (current : v.data.next = 2) : Retains v := by
  refine ⟨?_,fun _ => ⟨current,?_⟩⟩
  · change (List.range 48).flatMap (fun j =>
      Mutex.Lifetime.refs (100 + ·) (v.aux j)) = [101,102]
    rcases slots with yes|yes <;> rw [yes] <;> rfl
  rcases slots with yes|yes <;> rw [yes] <;> rfl

theorem back (slots : Slots v) (current : v.data.next = 2) (id : Post.Task) :
    Retains (Mutex.Accept.back (offeredAt v body l) id) := by
  refine ⟨?_,fun _ => ⟨current,?_⟩⟩
  · change (List.range 48).flatMap (fun j =>
      Mutex.Lifetime.refs (100 + ·) (setSlot v.aux 35 (some (HostSpawn.answer id)) j)) = [101,102]
    rcases slots with yes|yes <;> rw [yes] <;> cases id <;> rfl
  change v.aux 14 = none
  rcases slots with yes|yes <;> rw [yes] <;> rfl

theorem inLoop (h : InLoop p f body l fd cap v) (current : v.data.next = 2) :
    Retains v := by
  obtain ⟨_,_,_,_,frame,_,rfl⟩ := h
  exact retained (.inl frame.held) current

theorem retainedRead (hit : runPathAt b p f xs q = some v) :
    v.data.next = q.data.next := by
  induction xs generalizing q with
  | nil => cases hit; rfl
  | cons i xs ih =>
    rw [runPathAt] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,hit⟩ := hit
    split at hit <;> try contradiction
    simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨_,_,_,⟨⟨_,cursor⟩,_⟩,tail⟩ := hit
    exact (ih tail).trans cursor

theorem readAt (hit : Listener.Configured.receive p b q = some (flag,v,x))
    (current : q.data.next = 2) : v.data.next = 2 := by
  obtain ⟨_,_,_,run⟩ := (Listener.Configured.received hit).path
  exact (retainedRead run).trans current

variable {lim cost budget : Raw.Budget} {d : Again.Increment} {prior : Int}
    {sentAt : Mutex.Start}

theorem failed (slots : Slots v) (sent : send p b worker v = some (sentAt,child))
    (res : Resumed p lim sentAt none a) : Slots a := by
  have same := (Listener.Configured.sent sent).frame
  right
  rw [res.slots]
  change setSlot sentAt.aux 38 (some (.record 3 [])) = _
  rw [same]
  rcases slots with yes|yes <;> rw [yes]
  funext i
  by_cases eq : i = 38 <;> simp [setSlot,eq]

theorem unchanged (call : Refusal.Requested p cost a x d) : d.here.aux = a.aux := by
  obtain ⟨_,_,_,_,_,rfl⟩ := call.shape
  rfl

theorem afterCharge (call : Refusal.Requested p cost a x d) (slots : Slots a)
    (current : a.data.next = 2) (prior : Int) :
    Retains (d.resume 42 (EchoCounter.word prior)) := by
  have same := unchanged call
  have kept : Slots d.here := by unfold Slots; rw [same]; exact slots
  apply retained
  · exact kept
  change d.here.data.next = 2
  rw [call.data]
  exact current

#print axioms retained
#print axioms back
#print axioms inLoop
#print axioms retainedRead
#print axioms readAt
#print axioms failed
#print axioms unchanged
#print axioms afterCharge

end Balance.Handles
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
