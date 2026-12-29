import HostTaskRetryEntry

/-! Compose any finite list of negative replies with an optional
    final grant. The first setup runs once. Count only the answers
    consumed by the actual listener and preserve both shared cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q u : Start}
    {again : Bool} {x : Int} {o : Heap.Oracle} {n : Nat}


inductive Retries (p : Schema.Program) (depth : Nat) : Start → List Int → Start → Prop
  | done (q : Start) : Retries p depth q [] q
  | more {q w u : Start} {x : Int} {xs : List Int}
      (entry : Entry p depth q true w x) (tail : Retries p depth w xs u) :
      Retries p depth q (x::xs) u

variable {xs : List Int} {w : Start}

theorem Retries.cost (h : Retries p n q xs u) :
    u.ctrl.ticks = q.ctrl.ticks + 10*xs.length + (if first q && !xs.isEmpty then 6 else 0) ∧
    (xs ≠ [] → first u = false ∧ header u = true) := by
  induction h with
  | done => simp
  | @more a z v y ys e tail ih =>
    obtain ⟨_,back,away,tick⟩ := e.negative
    obtain ⟨later,last⟩ := ih
    simp only [away,Bool.false_and,Bool.false_eq_true,ite_false,Nat.add_zero] at later
    constructor
    · cases flag : first a <;> simp [flag] at tick ⊢ <;> omega
    · intro _
      cases ys with
      | nil =>
        cases tail
        exact ⟨away,back⟩
      | cons => exact last (by simp)

theorem Retries.accounts (h : Retries p n q xs u) :
    u.aux = q.aux ∧ u.data.next = q.data.next ∧ u.data.stock = q.data.stock ∧
    u.data.host.world.history.length = q.data.host.world.history.length + xs.length ∧
    (∀ i, u.data.host.tape i = q.data.host.tape (i + xs.length)) ∧
    (∀ i y, xs[i]? = some y → y < 0 ∧
      ∃ a : HostLive.Site, a.call.op = .accept ∧ (q.data.host.tape i a).val.status = y) := by
  induction h with
  | done => simp
  | @more a z v y ys e _ ih =>
    obtain ⟨aux,cursor,stock,count,unused,consumed⟩ := ih
    obtain ⟨same,one,two⟩ := e.still
    refine ⟨aux.trans same,cursor.trans one,stock.trans two,?_,?_,?_⟩
    · rw [count,e.logged,List.length_cons];omega
    · intro i
      rw [unused,← e.remaining,List.length_cons]
      rfl
    · intro i value atIndex
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at atIndex
        subst value
        exact ⟨e.negative.1,e.accept⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at atIndex
        have got := consumed i value atIndex
        rw [← e.remaining] at got
        exact got

theorem Retries.accept (h : Retries p n q xs u) (start : q.ctrl.ticks = 38)
    (grant : Entry p n u false w x) :
    w.ctrl.ticks = 57 + 10*xs.length ∧ 0 < x ∧ sharedCopy w = true ∧
    w.aux = q.aux ∧ w.data.next = q.data.next ∧ w.data.stock = q.data.stock ∧
    w.data.host.world.history.length = q.data.host.world.history.length + xs.length + 1 ∧
    (∀ i, w.data.host.tape i = q.data.host.tape (i + (xs.length+1))) ∧
    ∃ a : HostLive.Site, a.call.op = .accept ∧ (q.data.host.tape xs.length a).val.status = x := by
  obtain ⟨positive,copy,tick⟩ := grant.granted
  obtain ⟨aux,cursor,stock,count,left,_⟩ := h.accounts
  obtain ⟨same,one,two⟩ := grant.still
  refine ⟨?_,positive,copy,same.trans aux,one.trans cursor,two.trans stock,?_,?_,?_⟩
  · obtain ⟨elapsed,last⟩ := h.cost
    cases xs with
    | nil => cases h; simp [first,start] at tick ⊢;omega
    | cons =>
      rw [(last (by simp)).1] at tick
      simp [first,start] at elapsed
      simp at tick ⊢
      omega
  · rw [grant.logged,count]
  · intro i
    rw [← grant.remaining,Machine.tail,left,Nat.add_right_comm i 1]
    rfl
  · have hit := grant.accept
    simp only [left,Nat.zero_add] at hit
    exact hit


#print axioms Retries.cost
#print axioms Retries.accounts
#print axioms Retries.accept
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener
