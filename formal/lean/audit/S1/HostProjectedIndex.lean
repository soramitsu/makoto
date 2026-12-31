import HostProjectedBytes
import HostHeapFieldEffect
import HostFlowEntry

/-! Obtain the actual extent and index from the current store.
    A failed check reports bounds at that instruction. Success
    writes the same typed ticket used by the projected rule. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticVec (label)
open HostBox
variable {obs : Machine.Obs} {m : HostBox.Memory obs}

def OutOfRange (s : Store) (o : Schema.Operand) (q : Schema.Place) : Prop :=
  ∃ i t w, readOperand s o = some (number i .Usize,t) ∧
    rowAt t q = some w ∧ ¬ (0 ≤ i ∧ i < (w.hi-w.lo : Nat))

theorem index (names : Storage.Valid s) (model : Static.Models p f st s)
    (ok : Static.atomic p f st (.BoundsCheck dst o q) = some u) :
    (OutOfRange s o q ∧ Full.perform f s (.BoundsCheck dst o q) = .error .bounds) ∨
    ∃ t, Full.perform f s (.BoundsCheck dst o q) = .ok {data := t} ∧ Storage.Valid t := by
  simp only [Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,_,first,_,types,_,_,shape,_,⟨temp,rfl,safe,_,_⟩,_,bound,rfl⟩ := ok
  obtain ⟨v,r,read,good,modeled⟩ := Static.operandOk model first
  obtain ⟨i,rfl,range⟩ := Static.isNumber good
  obtain ⟨_,w,win⟩ := Static.windowed modeled types shape
    (Static.readyReaches safe) fun _ _ _ _ at' go => Static.readyFull modeled safe at' go
  by_cases inside : 0 ≤ i ∧ i < (w.hi-w.lo : Nat)
  · obtain ⟨t,_,stored,_,_⟩ := Static.entered' modeled bound (.number range)
    refine .inr ⟨{t with tickets := records q w [(dst,i.toNat)] ++ t.tickets},?_,?_⟩
    · simp only [Full.perform,temp,read,win.found,stored,number,require,must,ite_true,bind,Except.bind]
      simp [inside.1,inside.2,pure,Except.pure]
    have one : (number i .Usize).every label = true := by simp [Full.Value.every,label,number]
    exact assignEvery (t := t) (Storage.operand names read).2 one stored
  refine .inl ⟨⟨_,_,_,read,win.found,inside⟩,?_⟩
  simp only [Full.perform,temp,read,win.found,number,require,must,ite_true,bind,Except.bind]
  simp [inside]

theorem indexStep (names : Storage.Named m)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m.host.calls)
    (closed : Static.Closed p f) (ok : Static.atomic p f st (.BoundsCheck dst o q) = some u)
    (quiet : Calls.gentle f (.BoundsCheck dst o q) = true) (oracle : Heap.Oracle) :
    (OutOfRange m.host.calls.live.store o q ∧
      perform oracle p m (.BoundsCheck dst o q) = .error .bounds) ∨
    ∃ t, perform oracle p m (.BoundsCheck dst o q) =
        .ok {data := commit m ⟨t,m.next,m.stock⟩} ∧
      Calls.Fixed p f m.host.calls.live.store t ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put m.host.calls t) ∧
      Storage.Valid t := by
  have free : ((Calls.touched (.BoundsCheck dst o q)).all fun l =>
      !m.host.calls.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  have ordinary : perform oracle p m (.BoundsCheck dst o q) =
      HostBox.ordinary m (Machine.ordinary m.host
        (do let out ← Full.perform f m.host.calls.live.store (.BoundsCheck dst o q)
            return ⟨Machine.put m.host.calls out.data,out.advice,out.result⟩)) := by
    change HostBox.ordinary m (Machine.ordinary m.host
      (Calls.perform p m.host.calls (.BoundsCheck dst o q))) = _
    rw [Calls.perform,live.active,free]
    rfl
  rw [ordinary]
  rcases index names live.model ok with ⟨outside,failed⟩|⟨t,hit,valid⟩
  · exact .inl ⟨outside,by rw [failed]; rfl⟩
  have safe := Static.atomicOk live.model ok
  rw [hit] at safe
  have after : Static.After p f u {data := t} := safe
  refine .inr ⟨t,by rw [hit]; rfl,?_,live.put closed after.2.2
    (live.tickets.atomic ok hit),valid⟩
  intro i decl slot slice
  apply Calls.insideStays _ (Calls.insideOk hit)
  intro here
  simp only [Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,bound,_⟩ := ok
  simp only [Calls.whole,List.mem_singleton] at here
  subst i
  rw [Calls.boundFlat bound slot] at slice
  contradiction

#print axioms index
#print axioms indexStep
end Makoto.S1.HostReserve.Projected
