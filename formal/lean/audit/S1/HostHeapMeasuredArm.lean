import HostHeapMeasuredSlot

/-! Install the ticket for the measured row only in the successful arm.
    The existing rest-of-block cursor continues after the check. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Residue (measureAt)
open IndexGuard (guardedArm)

theorem ticket {s : Store} {p : Schema.Program} {f : Func} {st u : Static.St}
    {src dst len : Nat} {q : Schema.Place} {i : Int}
    (names : Valid s) (m : Static.Models p f st s)
    (ok : Static.atomic p f st (measureAt dst src q) = some u)
    (get : s.locals[src]? = some (number i .Usize))
    (size : Width s q len) (lo : 0 ≤ i) (hi : i < len) :
    ∃ t, Full.perform f s (measureAt dst src q) = .ok {data := t} ∧ Valid t := by
  simp only [measureAt,Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨t,b,first,_,_,_,_,_,_,⟨temp,rfl,_,_,_⟩,_,bound,rfl⟩ := ok
  have read : readOperand s (.Copy src) = some (number i .Usize,s) := by
    simp [readOperand,load,locate,get,resolve,Full.get,number,Full.Value.owners,
      Kind.owns,Full.Value.live,Full.Value.every,filled,guard]
  have same : st = b := by
    simp only [Static.operand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at first
    exact first.choose_spec.2.choose_spec.2.2
  subst b
  obtain ⟨w,found,rfl⟩ := size
  obtain ⟨_,_,raw,good,_⟩ := Static.operandOk m first
  rw [read] at raw
  cases raw
  obtain ⟨t',_,stored,_,_⟩ := Static.entered' m bound good
  unfold number at stored
  refine ⟨{t' with tickets := records q w [(dst,i.toNat)] ++ t'.tickets},?_,?_⟩
  · simp only [measureAt,Full.perform,temp,read,found,stored,number,require,must,
      ite_true,bind,Except.bind]
    simp [lo,hi,pure,Except.pure]
  · have one : (number i .Usize).every label = true := by simp [Full.Value.every,label,number]
    exact assignEvery (t := t') names one stored

variable {obs : Obs} {j : Job obs} {s : Memory obs}
    {u v : Static.St} {xs : Block} {a : Static.Out}
    {tick n d dst src len site : Nat} {i : Int} {x : Window} {q : Schema.Place} {span : Span}

private theorem closeAt (run : Borrow.Runs n j u xs a) (le : d ≤ n) (names : Named s)
    (ready : Ready j u s) (pos : machine.rest x = xs)
    (depth : j.saved.length + 1 + d ≤ j.b.depth) (room : Room j tick s d)
    (k : Spine Window) :
    Borrow.Reach j d tick (.block x::k) s (Keep j a k (Early.Back j a.next k)) := by
  have start : machine.rest x = xs ++ [] := by rw [List.append_nil,pos]
  refine Borrow.Reach.bind (run le names ready start depth room) ?_
  intro m z h r _ space post
  obtain ⟨last,post⟩ := post
  rcases post with jump|⟨y,rfl,done,w,eq,live⟩
  · exact Borrow.Reach.here space ⟨last,.inl jump⟩
  refine Borrow.Reach.done (Lap.pop (k := k) done live) rfl ?_ ⟨last,.inr ⟨rfl,w,eq,live⟩⟩
  simp only [Room] at space ⊢
  constructor <;> omega

theorem entered (ok : Calls.gentle j.f (Residue.measureAt dst src q) = true)
    (step : Static.atomic j.p j.f u (Residue.measureAt dst src q) = some v)
    (slot : s.host.calls.live.store.locals[src]? = some (number i .Usize))
    (extent : Width s.host.calls.live.store q len)
    (lo : 0 ≤ i) (hi : i < len)
    (run : Borrow.Runs n j v xs a) (le : d ≤ n) (names : Named s)
    (ready : Ready j u s) (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (room : Room j tick s d) (k : Spine Window) :
    Borrow.Reach j d tick (.block (machine.start (guardedArm src dst q site span xs))::k)
      s (Keep j a k (Early.Back j a.next k)) := by
  cases d
  · exact Borrow.Reach.zero
  rename_i d
  obtain ⟨time,stock⟩ := room
  obtain ⟨w,fetch,rest⟩ := Series.head (machine.init (guardedArm src dst q site span xs))
  obtain ⟨t,ran,valid⟩ := ticket names ready.frame.model step slot extent lo hi
  obtain ⟨next,move⟩ := Residue.advanceSlot (k := k) (tick := tick)
    ready (by trivial) ok step ran fetch (by omega)
  refine Borrow.Reach.one move rfl ?_
  apply closeAt run (by omega) valid next rest (by omega)
  exact ⟨by omega,by change d ≤ s.stock.length;omega⟩

#print axioms ticket
#print axioms entered
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Measured
