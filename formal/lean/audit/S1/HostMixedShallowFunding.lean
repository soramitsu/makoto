import HostMixedShallowSwitch

/-! Supply enough reference ticks for each bodyless call and keep
    actual publication choices at their original allocation indices.
    A lowered reference frame is used only to describe the outcomes. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}
variable {z : HostBox.Request emptyObs} {n : Nat}

def funded (req service : HostBox.Request emptyObs) (n : Nat) :=
  {tall req with
    budget := ⟨n+7,req.budget.depth+1⟩
    oracle := fun i =>
      if i = req.next then Counter.Both.allows req service n 1 0
      else if i = req.next+1 then Counter.Both.allows req service n 6 1
      else req.oracle i}

structure Funding (req service z : HostBox.Request emptyObs) (n : Nat) : Prop where
  time : n < req.budget.steps
  two : req.budget.depth = 2
  depth : req.budget.depth = service.budget.depth
  enough : n+2+3+1 < z.budget.steps
  cursor : z.next = req.next
  first : z.oracle z.next = Counter.Both.allows req service n 1 0
  second : z.oracle (z.next+1) = Counter.Both.allows req service n 6 1

theorem funding (time : n < req.budget.steps) (two : req.budget.depth = 2)
    (depth : req.budget.depth = service.budget.depth) :
    Funding req service (funded req service n) n :=
  ⟨time,two,depth,Nat.lt_succ_self _,rfl,by simp [funded,tall],by simp [funded,tall]⟩

theorem context (h : Context p (tall req) r x q addr cap) (service : HostBox.Request emptyObs)
    (n : Nat) : Context p (funded req service n) r x q addr cap := by
  have run := h.first
  exact ⟨h.toShape,⟨run.shape,run.parent,run.child,run.depth,run.deep,run.run,run.word⟩,
    h.second,h.frame⟩

theorem reference (two : req.budget.depth = 2)
    (mk : make p req.budget (startNode req r x q addr y) = some j)
    (service : HostBox.Request emptyObs) :
    let z := funded req service (position r x q y).ticks
    make p z.budget (node z r x q addr y) = some j := by
  intro z
  rw [Shallow.same two] at mk
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  have room : (node (tall req) r x q addr y).ctrl.ticks < z.budget.steps :=
    Nat.lt_add_of_pos_right (by decide : 0 < 7)
  exact (Clock.sameMake call.room room rfl p j 1).1.trans mk

theorem makeLower (mk : make p b a = some j) (same : u.steps = b.steps)
    (depth : a.ctrl.saved.length < u.depth) : make p u (lowerNode a) = some j := by
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  have matchSite : ∀ site, caller p u (lowerNode a) site = caller p b a site := by
    intro site
    have ok : (lowerNode a).ctrl.saved.length < u.depth := depth
    simp only [caller,ok,call.depth,same,decide_true]
    rfl
  rw [← mk]
  simp only [make,matchSite]
  rfl

theorem resultLower {x : Constructor.Wrap} (hit : wrapper p b a = some x)
    (same : u.steps = b.steps) :
    Constructor.result p u (lowerNode a) x o = lowerNode (Constructor.result p b a x o) := by
  obtain ⟨_,_,_,_,call,_⟩ := (Constructor.verified hit).call
  rw [Constructor.result,Wrap.turn call same]
  rfl

#print axioms funding
#print axioms context
#print axioms reference
#print axioms makeLower
#print axioms resultLower
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
