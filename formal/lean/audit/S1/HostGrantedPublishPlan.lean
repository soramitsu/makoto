import HostGrantedPublishRows

/-! Reduce the six-step checker to the observed slots at each
    publication boundary. The fixed trace consumes the two grant
    bits and yields exactly the allocation and binding actions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

namespace Metered

open Projected.Grant
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
namespace Automatic
variable {s t u : Mutex.Table} {a b c d e f : Mutex.Start}
    {n i : Nat} {h k : SharedHeap.State} {cs : List Sweep.Change}


def initial : Slots := ⟨0,false,[]⟩
def firstCell : Slots := ⟨1,false,[101]⟩
def secondCell : Slots := ⟨2,true,[101,102]⟩
def ready : Slots := ⟨2,false,[101,102]⟩

def plan := [initial,firstCell,firstCell,firstCell,secondCell,ready]

def simulate : Slots → List Slots → SharedHeap.State → Option (List Sweep.Change)
  | _,[],_ => some []
  | x,y::ys,h => do
    guard (decide (h.refs.Perm x.ids))
    let k ← Projected.Grant.paid h (moves x y)
    let rest ← simulate y ys k
    return moves x y ++ rest

def Edge (m : Mutex.Machine) (a b : Mutex.Start) (i j : Nat) :=
  ∀ s, Owned s a → s.cells.next = i →
    ∃ t, Family.PublicationCheck.forced m s = some t ∧ Owned t b ∧ t.cells.next = j

inductive Route (m : Mutex.Machine) : Nat → Mutex.Start → Slots → List Slots → Prop
  | done {i : Nat} {a : Mutex.Start} (endState : slots a = ready) : Route m i a ready []
  | more {i j : Nat} {a b : Mutex.Start} {x y : Slots} {ys : List Slots}
      (stamp : slots a = x) (go : Edge m a b i j)
      (later : Route m j b y ys) : Route m i a x (y::ys)

theorem Route.here {x : Slots} {xs : List Slots} (route : Route m i a x xs) :
    slots a = x := by cases route <;> assumption

theorem Route.play {x : Slots} {xs : List Slots} (route : Route m i a x xs)
    (alone : Owned s a) (cells : s.cells.next = i)
    (run : simulate x xs h = some cs) :
    ∃ t, Family.PublicationCheck.seed m xs.length s h = some (t,cs) ∧
      Family.scan t = true := by
  induction route generalizing s h cs with
  | done endState =>
    cases run
    exact ⟨_,rfl,scanned alone endState⟩
  | @more i j a b x y ys stamp go later ih =>
    simp only [simulate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Static.guarded] at run
    obtain ⟨_,balanced,k,charge,rest,steps,rfl⟩ := run
    obtain ⟨t,force,only,index⟩ := go s alone cells
    obtain ⟨u,tail,ok⟩ := ih only index steps
    have count : Payload.Inventory.balanced Projected.Grant.policy.view
        Projected.Grant.policy.read s h.refs = true := by
      rw [Payload.Inventory.balanced,inventory alone,stamp]
      exact balanced
    have moved := effects alone only
    rw [stamp,later.here] at moved
    refine ⟨u,?_,ok⟩
    simp only [Family.PublicationCheck.seed,count,force,moved,charge,
      tail,guard,ite_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def]

theorem tested : simulate initial plan (Projected.Grant.fresh 0) = some Family.installs := by
  let pad := List.replicate 16 Raw.Full.empty
  let a : Store := ⟨Raw.Full.unit::Raw.Full.unit::pad,[],[]⟩
  let b : Store := ⟨Raw.Full.empty::Raw.Full.unit::pad,[],[]⟩
  let c : Store := ⟨Raw.Full.empty::Raw.Full.empty::pad,[],[]⟩
  let s : SharedHeap.State := ⟨⟨a,0,[101,102]⟩,[]⟩
  let v : SharedHeap.State := ⟨⟨b,1,[102]⟩,[Family.row false []]⟩
  have first : readOperand s.data.store (.Move 0) = some (Raw.Full.unit,b) := by
    have eq : a.replace 0 Raw.Full.empty = some b := by simp [Store.replace,a,b,guard]
    change readOperand a _ = _
    rw [readOperand,eq]
    simp [load,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,guard,Raw.Full.unit,Value.live,Value.every,filled,a,b]
  have second : readOperand v.data.store (.Move 1) = some (Raw.Full.unit,c) := by
    have eq : b.replace 1 Raw.Full.empty = some c := by simp [Store.replace,b,c,guard]
    change readOperand b _ = _
    rw [readOperand,eq]
    simp [load,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,guard,Raw.Full.unit,Value.live,Value.every,filled,b,c]
  have one : Sweep.adjust grant s (.allocate 9 (.Move 0)) =
      some (SharedHeap.drawn s 9 Raw.Full.unit b 101 [102]) := by
    rw [Sweep.adjust,SharedHeap.allocate,first]
    rfl
  have two : Sweep.adjust grant v (.allocate 14 (.Move 1)) =
      some (SharedHeap.drawn v 14 Raw.Full.unit c 102 []) := by
    rw [Sweep.adjust,SharedHeap.allocate,second]
    rfl
  let firstPending := SharedHeap.drawn s 9 Raw.Full.unit b 101 [102]
  let secondPending := SharedHeap.drawn v 14 Raw.Full.unit c 102 []
  have step1 : Projected.Grant.paid s (moves initial firstCell) = some firstPending := by
    change Projected.Grant.paid s [.allocate 9 (.Move 0)] = _
    rw [Projected.Grant.paid,one]
    rfl
  have step2 : Projected.Grant.paid firstPending (moves firstCell secondCell) =
      some secondPending := by
    change Projected.Grant.paid v [.allocate 14 (.Move 1)] = _
    rw [Projected.Grant.paid,two]
    rfl
  have e0 : Projected.Grant.paid s (moves initial initial) = some s := rfl
  have e1 : Projected.Grant.paid firstPending (moves firstCell firstCell) = some firstPending := rfl
  change simulate initial plan s = _
  have t0 : decide (s.refs.Perm initial.ids) = true := rfl
  have t1 : decide (firstPending.refs.Perm firstCell.ids) = true := rfl
  have t2 : decide (secondPending.refs.Perm secondCell.ids) = true := rfl
  simp only [plan,simulate,e0,e1,step1,step2,t0,t1,t2,Option.bind_eq_bind,
    Option.bind_some,guard,ite_true]
  rfl

theorem checked (route : Route m 1 a initial plan) :
    ∃ s, Family.PublicationCheck.check m a = some s := by
  obtain ⟨s,run,ok⟩ := route.play (s := Mutex.initial a)
    ⟨Offset.Alone.alone _,rfl⟩ rfl tested
  change Family.PublicationCheck.seed m 6 (Mutex.initial a)
    (Projected.Grant.fresh 0) = some (s,Family.installs) at run
  exact ⟨s,by simp [Family.PublicationCheck.check,run,ok,Family.installs,Family.shape,guard]⟩

#print axioms Route.here
#print axioms Route.play
#print axioms tested
#print axioms checked
end Automatic

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
