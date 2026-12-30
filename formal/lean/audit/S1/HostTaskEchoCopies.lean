import HostTaskEchoTwice

/-! Bind the instruction sequence in the active parent to a real
    request and both new worker frames. Cloning captures cannot
    create a third cell or advance the allocation cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

namespace Again
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}


structure Offered (p : Schema.Program) (o : Heap.Oracle) (b : Raw.Budget)
    (q u c : Start) : Prop where
  valid : second q = true
  walk : Visits p b q EchoShared.launch u
  elapsed : u.ctrl.ticks = q.ctrl.ticks + 5
  clear : hole u 35 = true
  unchanged : u.data = q.data ∧ u.aux = q.aux
  created : ∃ x f src n one two a w,
    Relay.Entry.Socket.descriptor q = some x ∧ p.fns[10]? = some f ∧
    parentSlots q = some src ∧
    EchoShared.putCopy o q.data.next 12 31 32 src.slots = some (n,one) ∧
    EchoShared.putCopy o n 17 33 34 one = some (q.data.next,two) ∧
    HostSpawn.Decoded.Prepared f {src with slots := two} 35 14 EchoParent.captures a ∧
    Relay.run p a 4 7 (Relay.echo cells x 0) root.budget u = some (c,w) ∧
    Relay.Result p {src with slots := two} a 7 (Relay.echo cells x 0) root.budget u c w

theorem offered (ok : refork p o b q = some (u,c)) : Offered p o b q u c := by
  simp only [refork,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,valid,x,read,f,atF,z,path,_,free,src,slots,n,one,mu,m,two,count,
    _,rfl,a,request,child,w,sent,rfl,rfl⟩ := ok
  obtain ⟨seen,mem,held⟩ := visited path
  obtain ⟨cost,hole⟩ := Bool.and_eq_true_iff.mp free
  have made := HostSpawn.Decoded.prepared request
  have ok : Relay.admissible p a EchoParent.captures.length 7 (Relay.echo cells x 0)
      root.budget = true := by
    change Relay.admissible p a 4 7 (Relay.echo cells x 0) root.budget = true
    cases h : Relay.admissible p a 4 7 (Relay.echo cells x 0) root.budget <;> try rfl
    rw [Relay.run,h] at sent
    contradiction
  obtain ⟨_,_,found,result⟩ := Relay.advance made ok z
  cases Option.some.inj (found.symm.trans sent)
  exact ⟨valid,seen,beq_iff_eq.mp cost,hole,⟨mem,held⟩,x,f,src,n,one,two,a,w,
    read,atF,slots,mu,count,made,sent,result⟩

theorem Offered.backTo (h : Offered p o b q u c) (free : Separate q) (j : Post.Task) :
    Separate (Mutex.Accept.back u j) ∧ (Mutex.Accept.back u j).data = q.data ∧
    (Mutex.Accept.back u j).aux 35 = some (HostSpawn.answer j) ∧
    ∀ i, i ≠ 35 → (Mutex.Accept.back u j).aux i = q.aux i := by
  obtain ⟨mem,aux⟩ := h.unchanged
  refine ⟨?_,mem,rfl,fun i ne => (slot_frame _ _ ne).trans (congrFun aux _)⟩
  intro i has
  by_cases eq : i = 35
  · subst i; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h.clear).1
  · simp [Mutex.Accept.back,setSlot,eq,aux] at has
    simp [Mutex.Accept.back,store,mem]
    exact free i has

theorem Offered.fork (h : Offered p o b q u c) (up : Contains big b) :
    ∃ s, Fork p big q c (Mutex.Accept.back u) s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,issued,_,result⟩ := h.created
  have started := result.cursor.1
  rw [issued.workerId] at started
  exact visitsFork (args := [.copy 50 31 32 12,.move 51 32 31,.copy 52 33 31 17,.move 53 34 33])
    (site := 54) (dst := 35) (socket := 27) (mu := 32) (atom := 34) (index := 21)
    up started h.walk

#print axioms offered
#print axioms Offered.backTo
#print axioms Offered.fork
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
