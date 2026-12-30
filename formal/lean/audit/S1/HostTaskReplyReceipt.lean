import HostTaskReplyWord

/-! Read the previous receipt before replacing it. A first refusal
    starts with two empty locals. Subsequent refusals start with
    matching in-range words. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

namespace Refusal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Raw.Full.Goal
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}
variable {y : Int} {d : Again.Increment} {lim : Raw.Budget}

def prior (s : Store) : Prop := s.locals[43]? = some Raw.Full.empty ∨
  ∃ z, Raw.Data.inRange .U64 z = true ∧ s.locals[43]? = some (EchoCounter.word z)

theorem room (r : Requested p b v x d) :
    EchoCounter.writable (store d.here) 42 ∧ prior (store d.here) := by
  obtain ⟨_,_,_,old⟩ := r.path.writable
  rcases old with ⟨first,second⟩|⟨z,valid,first,second⟩
  · exact ⟨⟨_,first,by simp [Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩,.inl second⟩
  · exact ⟨⟨_,first,EchoCounter.wordFree z⟩,.inr ⟨z,valid,second⟩⟩

def returnedWord (d : Again.Increment) (y : Int) := d.resume 42 (EchoCounter.word y)

theorem readWord (r : Requested p b v x d) (y : Int) :
    let u := returnedWord d y
    (store u).locals[42]? = some (EchoCounter.word y) ∧
    prior (store u) ∧ EchoCounter.writable (store u) 43 := by
  intro u
  obtain ⟨blank,old⟩ := room r
  obtain ⟨_,read,rest⟩ := EchoCounter.installed blank (EchoCounter.wordLive y)
  have same : (store u).locals[43]? = (store d.here).locals[43]? := rest 43 (by decide)
  refine ⟨read,?_,?_⟩
  · unfold prior
    rw [same]
    exact old
  · unfold EchoCounter.writable
    rw [same]
    rcases old with clear | ⟨z,_,before⟩
    · exact ⟨_,clear,by simp [Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩
    · exact ⟨_,before,EchoCounter.wordFree z⟩

theorem statuses (h : Prepared p f v x) :
    let z := (answer v.data x).status
    let s := (saved v.data x).host.calls.live.store
    Raw.Data.inRange .I64 z = true ∧ s.locals[40]? = some (number z .I64) ∧
    s.locals[41]? = some (number z .I64) := by
  intro z s
  have room := h.room
  simp only [writable,Option.any_eq_true] at room
  obtain ⟨_,idx,_⟩ := room
  have wide := (List.getElem?_eq_some_iff.mp idx).1
  unfold store at wide
  obtain ⟨_,_,_,fits,_⟩ := closing h.call h.shape
  refine ⟨?_,?_,?_⟩
  · change -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807 at fits
    simp [Raw.Data.inRange,Raw.Data.bits,Raw.Data.signed]
    omega
  · have less : 40 < v.data.host.calls.live.store.locals.length := by omega
    simp [s,z,saved,closed,update,Machine.put,HostLive.write,less]
  · simp [s,z,saved,closed,update,Machine.put,HostLive.write,wide]

#print axioms room
#print axioms readWord
#print axioms statuses
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
