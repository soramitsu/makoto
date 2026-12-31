import HostProjectedCallsRoute

/-! A suspended activation keeps its original slice lengths, backing
    names and static type information for the precise resumption site.
    The postcondition for returned loans quantifies over all compatible
    callee outputs. No history of successful calls is assumed. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

def frame (fid : Nat) (k : Spine Window) : Raw.Frame Window := ⟨fid,k,false,false⟩

def pc (fid : Nat) (saved : List (Raw.Frame Window)) (tick : Nat) (k : Spine Window) :
    Config Window := ⟨frame fid k,saved,tick⟩

inductive Saved (p : Schema.Program) (ids : List Nat) (root : Func) (input : List Full.Value) :
    Func → (Nat → Nat) → Calls.Targets → Option Nat →
      List (Raw.Frame Window) → List Calls.Act → Prop
  | home {targets dst : _} : Saved p ids root input root (Calls.sizes input) targets dst [] []
  | caller {f g L up targets dst u sizes k saved rest : _}
      (decl : Calls.declared p f = true) (standing : Calls.Stands p f up)
      (sized : Calls.Sized p f sizes up.store)
      (tickets : TicketTypes f up.store) (names : Storage.Valid up.store)
      (wait : Calls.Waits p f g L up targets dst u) (resume : Route p ids f u k)
      (older : Saved p ids root input f sizes up.back up.dst saved rest) :
      Saved p ids root input g L targets dst (frame up.fid k :: saved) (up::rest)

structure Active (p : Schema.Program) (ids : List Nat) (root : Func) (a : Request obs) (f : Func)
    (L : Nat → Nat) (st : Static.St) (fid : Nat)
    (saved : List (Raw.Frame Window)) (m : HostBox.Memory obs) : Prop where
  decl : Calls.declared p f = true
  standing : Calls.Stands p f m.host.calls.live
  index : m.host.calls.live.fid = fid
  active : StaticSite.Frame p f (Calls.viewsOf f) st m.host.calls
  sized : Calls.Sized p f L m.host.calls.live.store
  names : Storage.Named m
  height : m.host.calls.room + saved.length + 1 = a.budget.depth
  held : Saved p ids root a.args f L m.host.calls.live.back m.host.calls.live.dst
    saved m.host.calls.saved

def Ready (p : Schema.Program) (ids : List Nat) (root : Func) (a : Request obs)
    (c : Config Window) (m : HostBox.Memory obs) : Prop :=
  ∃ f L st fid saved tick k, c = pc fid saved tick k ∧
    Active p ids root a f L st fid saved m ∧ Route p ids f st k

theorem Active.weaken (h : Active p ids root a f L st fid saved m)
    (sub : Static.Sub p f st u) : Active p ids root a f L u fid saved m :=
  {h with active := ⟨h.active.active,h.active.shared,h.active.shape,
    sub _ h.active.model,h.active.tickets⟩}

theorem Active.updated (h : Active p ids root a f L st fid saved m)
    (host : z.host = {m.host with calls := Machine.put m.host.calls z.host.calls.live.store})
    (fixed : Calls.Fixed p f m.host.calls.live.store z.host.calls.live.store)
    (after : StaticSite.Frame p f (Calls.viewsOf f) u z.host.calls)
    (names : Storage.Named z) : Active p ids root a f L u fid saved z := by
  refine ⟨h.decl,?_,?_,after,h.sized.fixed fixed,names,?_,?_⟩
  · rw [host]
    exact ⟨h.standing.fn,h.standing.views,h.standing.back⟩
  · rw [host]; exact h.index
  · rw [host]; exact h.height
  · rw [host]; exact h.held

#print axioms Active.weaken
#print axioms Active.updated
end Makoto.S1.HostReserve.Projected.CallsFlow
