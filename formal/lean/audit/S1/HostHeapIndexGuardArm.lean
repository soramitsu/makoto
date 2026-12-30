import HostHeapIndexGuardTest

/-! Only the selected true branch may use the comparison fact.
    Execute the actual bounds instruction before interpreting the
    remainder of that arm at its current position. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.IndexGuard
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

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

def guardedArm (src dst : Nat) (q : Schema.Place) (site : Nat) (sp : Span) (xs : Block) :=
  (⟨Residue.measureAt dst src q,site,sp⟩ : Stmt)::xs

theorem entered (ok : Calls.gentle j.f (Residue.measureAt dst src q) = true)
    (step : Static.atomic j.p j.f u (Residue.measureAt dst src q) = some v)
    (slot : s.host.calls.live.store.locals[src]? = some (number i .Usize))
    (extent : Residue.width j.p j.f u q = some len)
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
  obtain ⟨t,ran,valid⟩ := Residue.measured names ready.frame.model step slot extent lo hi
  obtain ⟨next,move⟩ := Residue.advanceSlot (k := k) (tick := tick)
    ready (by trivial) ok step ran fetch (by omega)
  refine Borrow.Reach.one move rfl ?_
  apply closeAt run (by omega) valid next rest (by omega)
  exact ⟨by omega,by change d ≤ s.stock.length;omega⟩

#print axioms entered
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.IndexGuard
