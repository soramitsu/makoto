import HostTaskReplyReceipt

/-! The pending receipt must agree with the earlier signed close
    status. The unsigned word is the scheduler's answer, independent
    of that status and the prior receipt. -/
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

theorem readyToCount (h : Prepared p f v x) (r : Requested p b v x d)
    (clear : v.aux 37 = none) (ok : Raw.Data.inRange .U64 y = true) :
    Cycle.pending (returnedWord d y) = true := by
  let w := returnedWord d y
  obtain ⟨read,prev,_⟩ := readWord r y
  obtain ⟨valid,forty,next⟩ := statuses h
  have aux : w.aux = v.aux := r.path.closed.same
  have selected : Again.selection w = some none := by
    simp [Again.selection,aux,clear,(charged r.check).2.2.1]
  have pos : Again.atPC w = 64 := r.next
  have counted : Again.counted w = true := by
    change (store w).locals[42]? = _ at read
    simp [Again.counted,selected,read,pos,EchoCounter.word,number,ok]
  have here : (store w).locals[40]? = some (number (answer v.data x).status .I64) := by
    change (EchoCounter.put (store d.here) 42 (EchoCounter.word y)).locals[40]? = _
    simp [EchoCounter.put,store,r.data,forty]
  have there : (store w).locals[41]? = some (number (answer v.data x).status .I64) := by
    change (EchoCounter.put (store d.here) 42 (EchoCounter.word y)).locals[41]? = _
    simp [EchoCounter.put,store,r.data,next]
  change prior (store w) at prev
  change Cycle.pending w = true
  rcases prev with old|⟨z,range,old⟩
  · simp [Cycle.pending,here,there,old,counted,number,Raw.Full.empty,valid]
  · simp [Cycle.pending,here,there,old,counted,number,EchoCounter.word,valid,range]

theorem copy (h : Prepared p f v x) (r : Requested p b v x d)
    (dest : slots f = true) (ok : Raw.Data.inRange .U64 y = true) :
    let w := returnedWord d y
    let z := receipt d.here.data y
    Machine.perform p w.data.host copyWord = .ok {data := z.host} ∧
    Calls.shape p z.host.calls = true ∧ vacant z = true ∧
    z.host.calls.live.store.locals[38]? = some Raw.Full.empty := by
  intro w z
  obtain ⟨read,_,room⟩ := readWord r y
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp dest
  have typed : Calls.shape p d.here.data.host.calls = true := by
    rw [r.data]
    exact (effects h).2.2.2.1
  have idx : p.fns[d.here.data.host.calls.live.fid]? = some f := by
    rw [r.data]
    exact (Machine.checked h.call).1
  have views : d.here.data.host.calls.live.views = [] := by
    rw [r.data]
    exact h.views
  have first := storeWord idx one ok typed
  refine ⟨copyEffect (a := put d.here.data 42 y) idx views read room,
    storeWord (a := put d.here.data 42 y) idx two ok first,?_,?_⟩
  · simp [z,receipt,put,Machine.put,EchoCounter.put,vacant]
    simpa [vacant] using r.path.closed.clear
  · simp [z,receipt,put,Machine.put,EchoCounter.put]
    exact r.path.closed.errorSlot

#print axioms readyToCount
#print axioms copy
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
