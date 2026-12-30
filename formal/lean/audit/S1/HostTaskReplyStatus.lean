import HostTaskReplyClose

/-! PC 62 saves the status into the ordinary store. On another
    refusal that slot may already contain the prior status. -/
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

def save : StmtKind := .Let 41 (.Use (.Copy 40))

def writable (s : Store) := s.locals[41]?.any fun v => v.owners.isEmpty

def signedSlot (f : Func) := f.locals[41]?.any fun d => decide (d.ty = .Int .I64)

theorem assignStatus (room : writable s = true) (clear : s.tickets = []) (t : Host.State) :
    Raw.Full.assign s ⟨41,[]⟩ (number t.status .I64) =
      some (HostLive.write s 41 none t) := by
  simp only [writable,Option.any_eq_true,List.isEmpty_iff] at room
  obtain ⟨v,read,free⟩ := room
  obtain ⟨inside,e⟩ := List.getElem?_eq_some_iff.mp read
  simp [Raw.Full.assign,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,Raw.Full.patch,
    Store.replace,HostLive.write,guard,inside,e,free,clear]

theorem typedStatus (room : writable s = true) (signed : signedSlot f = true)
    (typed : Raw.Full.typed p f s = true) (fits : Ty.i64.Fits t.status) :
    Raw.Full.typed p f (HostLive.write s 41 none t) = true := by
  simp only [writable,Option.any_eq_true,List.isEmpty_iff] at room
  have wrote := HostLive.write_ok (slot := none) (old := t.buf) room
    (by intro j eq; cases eq) rfl fits
  apply wrote.typed typed
  · intro d slot
    simpa [signedSlot,slot] using signed
  · intro j _ eq
    cases eq

theorem saving (idx : p.fns[a.host.calls.live.fid]? = some f)
    (views : a.host.calls.live.views = []) (typed : Calls.shape p a.host.calls = true)
    (read : a.host.calls.live.store.locals[40]? = some (number t.status .I64))
    (fits : Ty.i64.Fits t.status) (signed : signedSlot f = true)
    (room : writable a.host.calls.live.store = true)
    (clear : a.host.calls.live.store.tickets = []) :
    Machine.perform p a.host save = .ok {data := (update a 41 t).host} ∧
      Calls.shape p (update a 41 t).host.calls = true := by
  constructor
  · have safe : ((Calls.touched (.Let 41 (.Use (.Copy 40)))).all (fun l => !a.host.calls.live.views.contains l)) =
        true := by rw [views]; rfl
    have copied := EchoReceive.copy read (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)
    simp only [Machine.perform,Machine.marked,Machine.ordinary,Calls.perform,idx,safe,
      save,Calls.inside,Raw.Full.perform,Raw.Full.compute,copied,must,require,bind,Except.bind,
      pure,Except.pure,assignStatus room clear t]
    rfl
  · simp only [update,Calls.shape,Calls.State.acts,Machine.put,List.all_cons,idx,
      Bool.and_eq_true] at typed ⊢
    exact ⟨typedStatus room signed typed.1 fits,typed.2⟩

#print axioms assignStatus
#print axioms typedStatus
#print axioms saving
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
