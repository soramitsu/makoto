import HostCellRelaySocketWorkers

/-! Read the live positive socket from the ordinary frame. Keep
    the parent memory checks, including the second copy of the
    socket, the empty temporary slots and the cell destinations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192


open SharedHeap.Schedule EchoParent
open Schedule (left book mixed Payloads)
open Continuous.Rounds (trace next)
variable {p : Schema.Program} {s : Mutex.Chain} {f g : Func} {q u v z w child : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}
    {k : List (Raw.Frame Raw.Window)} {name : Nat → Nat} {b : Raw.Budget}
    {a r t : Table} {out : Choices.State} {body : EchoStart.Body} {sp : Span} {x : Int}
    {decl : Out} {log : Constructor.Entry.Transcript.Log}

def descriptor (q : Start) : Option Int := do
  let some (Raw.Full.Value.node (.number x .I64) []) := (store q).locals[27]? | none
  return x

def parentFor (q : Start) (x : Int) : Bool :=
  let calls := q.data.host.calls
  let s := calls.live.store
  q.data.next == 2 && calls.live.fid == 10 && calls.saved.isEmpty &&
    calls.live.views.isEmpty && calls.live.back.isEmpty && s.tickets.isEmpty &&
    q.data.host.world.history.length == 4 && Mutex.Accept.vacant q.data &&
    s.locals[21]? == some (number 0 .U64) && s.locals[26]? == some (number x .I64) &&
    s.locals[27]? == some (number x .I64) &&
    [31,32,33,34,35].all (fun i => s.locals[i]? == some Raw.Full.empty)

theorem original (q : Start) : parentFor q 1 = parentData q.data := rfl

theorem loaded (saved : (store u).locals[27]? = some (number x .I64)) :
    descriptor u = some x := by
  rw [descriptor,saved]
  rfl

theorem remembered (frame : u.aux = Mutex.Accept.fixed) (free : Separate u)
    (cursor : u.data.next = 2) (ok : accepted u x = true) :
    descriptor u = some x ∧ parentFor u x = true ∧ Raw.Data.inRange .I64 x = true ∧
    0 < x ∧ u.ctrl.ticks = 57 := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pos,range⟩,loop⟩,state⟩,count⟩,first⟩,saved⟩,_⟩,holes⟩ := ok
  have loc := position loop
  have poll := (polling state (by decide)).1
  refine ⟨loaded saved,?_,range,pos,loc.ticks⟩
  have vacant : Mutex.Accept.vacant u.data = true := by
    have mu := free 12 (by rw [frame]; rfl)
    have atom := free 17 (by rw [frame]; rfl)
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr mu,beq_iff_eq.mpr atom⟩
  simp only [parentFor,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cursor,loc.active⟩,loc.bottom⟩,loc.views⟩,loc.back⟩,poll.tickets⟩,
    count⟩,vacant⟩,poll.parent⟩,first⟩,saved⟩,?_⟩
  intro i mem
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp holes i mem)).1

theorem carried (q : Start) (j : Post.Task) (data : z.data = q.data) :
    descriptor (Mutex.Accept.back z j) = descriptor q ∧
    parentFor (Mutex.Accept.back z j) x = parentFor q x := by
  simp only [Mutex.Accept.back,descriptor,store,parentFor,data,and_self]

#print axioms original
#print axioms loaded
#print axioms remembered
#print axioms carried
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
