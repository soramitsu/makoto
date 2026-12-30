import HostCellRelayExploration

/-! Use the actual positive socket carried in the store and the
    issued request. The same descriptor is copied into the task
    closure and into the first service call. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

open EchoParent

def accepted (u : Start) (socket : Int) :=
  decide (0 < socket) && Raw.Data.inRange .I64 socket &&
  atLoop u 10 57 && poll u 1 && u.data.host.world.history.length == 4 &&
    (store u).locals[26]? == some (number socket .I64) &&
    (store u).locals[27]? == some (number socket .I64) &&
    sharedCopy u && [31,32,33,34,35].all (hole u)

variable {socket : Int} {out : Out} {z : Start}

theorem delivered [Meaning] (ready : Mutex.Ready p s) (one : o 0 = true) (two : o 1 = true)
    (checked : Launch.inspect p = some (f,out)) (frame : u.aux = Mutex.Accept.fixed)
    (ok : accepted u socket = true) :
    InLoop u 10 57 ∧ parentSlots u = some (cells.parent socket 0) ∧
      EchoParent.Fork p cells socket 0 (store u) ∧ Launch.Delivered p f out cells socket 0 := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pos,range⟩,loop⟩,state⟩,_⟩,_⟩,saved⟩,_⟩,_⟩ := ok
  have parent := (polling state (by decide)).1.parent
  obtain ⟨_,fork,sent⟩ := ready.links one two checked saved parent (by omega) range (by decide)
  refine ⟨position loop,?_,fork,sent⟩
  simp only [parentSlots,saved,parent]
  change some (Mutex.attach u socket 0) = _
  simp only [Mutex.attach,frame]
  rfl

theorem requested [Meaning] (ready : Mutex.Ready p s) (one : o 0 = true) (two : o 1 = true)
    (checked : Launch.inspect p = some (f,out))
    (frame : u.aux = Mutex.Accept.fixed) (ok : accepted u socket = true)
    (path : checkPath p u = some z) :
    Mutex.Accept.prepare p o u = some (z,Relay.request cells socket 0) := by
  obtain ⟨_,snapshot,fork,sent⟩ := delivered ready one two checked frame ok
  obtain ⟨_,first,second,_⟩ := fork.clonedArgs o u.data.next
  have copied : HostSpawn.Decoded.request f
      {cells.parent socket 0 with slots := (cells.cloned socket 0).slots}
      35 14 captures = some (Relay.request cells socket 0) := fork.dispatch sent.source
  have free := (Bool.and_eq_true_iff.mp ok).2
  simp [Mutex.Accept.prepare,sent.source,free,path,snapshot,first,second,copied,guard]

structure Issued [Meaning] (p : Schema.Program) (f : Func) (out : Out) (u z : Start)
    (socket : Int) : Prop where
  received : Launch.Delivered p f out cells socket 0
  typed : EchoParent.Fork p cells socket 0 (store u)
  actual : ∀ o : Heap.Oracle, o 0 = true → o 1 = true →
    Mutex.Accept.prepare p o u = some (z,Relay.request cells socket 0)
  moves : Visits p root.budget u EchoShared.launch z
  caller : ∀ j, Separate (Mutex.Accept.back z j) ∧ (Mutex.Accept.back z j).ctrl.ticks = 62 ∧
    (Mutex.Accept.back z j).data = u.data ∧ (Mutex.Accept.back z j).aux 35 = some (HostSpawn.answer j)

theorem issue [Meaning] (ready : Mutex.Ready p s)
    (checked : Launch.inspect p = some (f,out))
    (frame : u.aux = Mutex.Accept.fixed) (free : Separate u) (ok : accepted u socket = true)
    (path : checkPath p u = some z) : Issued p f out u z socket := by
  obtain ⟨loop,_,fork,sent⟩ := delivered (o := grant) ready rfl rfl checked frame ok
  have result := fun j => resumed path free j
  refine ⟨sent,fork,fun _ one two => requested ready one two checked frame ok path,
    (result none).1,?_⟩
  intro j
  obtain ⟨_,time,clear,data,slot,_⟩ := result j
  exact ⟨clear,time.trans (congrArg (· + 5) loop.ticks),data,slot⟩

#print axioms delivered
#print axioms requested
#print axioms issue
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
