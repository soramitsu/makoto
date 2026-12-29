import HostTaskRetryRoute

/-! Characterize a single listener transition. Check the response at the front of the actual host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


def budget (depth : Nat) (q : Start) (again : Bool) : Raw.Budget :=
  ⟨q.ctrl.ticks + price q again,depth⟩

structure Entry (p : Schema.Program) (depth : Nat) (q : Start) (again : Bool)
    (u : Start) (x : Int) : Prop where
  start : ready q = true
  trace : ∃ f, p.fns[10]? = some f ∧
    runPathAt (budget depth q again) p f (path q again) q = some u
  tick : u.ctrl.ticks = q.ctrl.ticks + price q again
  logged : u.data.host.world.history.length = q.data.host.world.history.length + 1
  status : result again u = some x
  accept : ∃ a : HostLive.Site, a.call.op = .accept ∧ (q.data.host.tape 0 a).val.status = x
  remaining : Machine.tail q.data.host.tape = u.data.host.tape


theorem Entry.negative (h : Entry p n q true u x) :
    x < 0 ∧ header u = true ∧ first u = false ∧
    u.ctrl.ticks = q.ctrl.ticks + (if first q then 16 else 10) := by
  obtain ⟨lt,back⟩ := (answer h.status).2
  have cost := h.tick
  have start := h.start
  simp only [ready,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at start
  refine ⟨lt,back,?_,?_⟩
  · have atStart := start.2
    simp only [first,beq_iff_eq] at atStart
    simp only [price,first,beq_iff_eq,ite_true] at cost
    simp [first]
    split at cost <;> omega
  · cases flag : first q <;> simp [price,flag] at cost ⊢ <;> exact cost

theorem Entry.granted (h : Entry p n q false u x) :
    0 < x ∧ sharedCopy u = true ∧
    u.ctrl.ticks = q.ctrl.ticks + (if first q then 19 else 13) := by
  obtain ⟨lt,copy⟩ := (answer h.status).2
  refine ⟨lt,copy,?_⟩
  have cost := h.tick
  cases flag : first q <;> simp [price,flag] at cost ⊢ <;> exact cost

theorem Entry.still (h : Entry p n q again u x) :
    u.aux = q.aux ∧ u.data.next = q.data.next ∧ u.data.stock = q.data.stock := by
  have keep {b : Raw.Budget} {f : Func} {xs : List Nat} {a z : Start}
      (ran : runPathAt b p f xs a = some z) :
      z.aux = a.aux ∧ z.data.next = a.data.next ∧ z.data.stock = a.data.stock := by
    induction xs generalizing a with
    | nil => cases ran; exact ⟨rfl,rfl,rfl⟩
    | cons i xs ih =>
      rw [runPathAt] at ran
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ran
      obtain ⟨_,_,ran⟩ := ran
      split at ran <;> try contradiction
      simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,beq_iff_eq] at ran
      obtain ⟨_,_,_,⟨⟨_,cursor⟩,stock⟩,next⟩ := ran
      obtain ⟨aux,one,two⟩ := ih next
      exact ⟨aux,one.trans cursor,two.trans stock⟩
  obtain ⟨_,_,ran⟩ := h.trace
  exact keep ran


#print axioms Entry.negative
#print axioms Entry.granted
#print axioms Entry.still
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
