import HostHeapApartTest

/-! Use the proof from the selected arm at the actual call. Once the
    callee has restored its arguments, scan the tail without keeping the
    comparison as an invariant. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Early (Back)

def loan (dst : Option Nat) (i : Nat) (args : List Arg) (ghosts : List Spec)
    (site : Nat) (loc : Span) (rest : Block) : Block :=
  ⟨.Call dst (.Fn i) args ghosts,site,loc⟩::rest

variable {obs : Obs} {j : Job obs} {st u : Static.St} {g : Func}
    {s : Memory obs} {tick n d i site : Nat} {loc : Span} {xs : Block}
    {dst : Option Nat} {args : List Arg} {ghosts : List Spec} {a : Static.Out}

theorem borrowed (fn : j.p.fns[i]? = some g) (plain : g.intrinsic = none)
    (quiet : Calls.gentle j.f (.Call dst (.Fn i) args ghosts) = true)
    (edge : Calls.callee (Calls.placesWith true) j.p j.f st dst i args ghosts = some u)
    (ok : Borrow.Function obs j.p g n) (apart : Calls.Disjoint s.host.calls.live.store args)
    (tail : Borrow.Runs (n+1) j u xs a)
    (le : d ≤ n+1) (names : Named s) (ready : Ready j st s)
    (depth : j.saved.length + 1 + d ≤ j.b.depth) (room : Room j tick s d) (k : Spine Window) :
    Borrow.Reach j d tick (.block (machine.start (loan dst i args ghosts site loc xs))::k) s
      (Keep j a k (Back j a.next k)) := by
  have duty : Calls.Sound j.p j.f g s.host.calls.live.store args := by
    refine ⟨apart,?_⟩
    intro op vs looks back t prim _
    simp [Calls.opOf,plain] at prim
  have start := machine.init (loan dst i args ghosts site loc xs)
  refine Borrow.Reach.bind (Borrow.invokeAt (site := site) (loc := loc) (rest := xs)
    (Calls.placesWithLend true) fn plain quiet edge ok duty le names ready start depth room) ?_
  intro m z h r _ space post
  obtain ⟨valid,post⟩ := post
  rcases post with ⟨_,_,_,no,_⟩|⟨y,rfl,after,_,eq,awake⟩
  · contradiction
  cases Option.some.inj eq
  have left : machine.rest y = xs ++ [] := by rw [List.append_nil,after]
  refine Borrow.Reach.bind (tail (by omega) valid awake left (by omega) space) ?_
  intro u t h r _ room' post
  obtain ⟨live,post⟩ := post
  rcases post with jump|⟨y,rfl,done,v,eq,back⟩
  · exact Borrow.Reach.here room' ⟨live,.inl jump⟩
  refine Borrow.Reach.done (Lap.pop (k := k) done back) rfl ?_ ⟨live,.inr ⟨rfl,v,eq,back⟩⟩
  simp only [Room] at room' ⊢
  constructor <;> omega

#print axioms borrowed
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Apart
