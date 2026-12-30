import HostCellRelaySocketFrame

/-! Dispatch the evaluated spawn request with its own descriptor.
    Check the optional task reply and the parent's ordinary frame
    again when converting the reply into the source option. -/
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
variable {j : Post.Task} {stop last : Post.Config}

def offer (p : Schema.Program) (o : Heap.Oracle) (q : Start) : Option (Start × Start) := do
  let x ← descriptor q
  guard (accepted q x && parentFor q x && parentClear q.aux && Post.room q)
  let (z,a) ← Mutex.Accept.prepare p o q
  let (child,_) ← Relay.run p a 4 7 (echo cells x 0) root.budget z
  return (z,child)

def convert (p : Schema.Program) (q : Start) : Option Start := do
  let x ← descriptor q
  guard (q.ctrl.live.fid == 10 && parentClear q.aux && parentFor q x &&
    decide (0 < x) && Raw.Data.inRange .I64 x)
  let some (.shared (.mutex 1)) := q.aux 12 | none
  let some (.shared (.atomic 2)) := q.aux 17 | none
  let j ← match q.aux 35 with
    | some (.optional none) => some none
    | some (.optional (some (.task 2))) => some (some 2)
    | _ => none
  Post.initialPart p j q

structure Parent (p : Schema.Program) (u z : Start) (x : Int) : Prop where
  frame : u.aux = Mutex.Accept.fixed
  free : Separate u
  cursor : u.data.next = 2
  ok : accepted u x = true
  path : checkPath p u = some z
  fid : z.ctrl.live.fid = 10

theorem Parent.same (h : Parent p u z x) :
    z.aux = Mutex.Accept.fixed ∧ z.data = u.data ∧ z.ctrl.ticks = 62 := by
  have ok := h.path
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,path,costSlot,cost,_,_,rfl⟩ := ok
  obtain ⟨_,mem,aux⟩ := visited path
  have later := (remembered h.frame h.free h.cursor h.ok).2.2.2.2
  exact ⟨aux.trans h.frame,mem,cost.trans (congrArg (· + 5) later)⟩

theorem Parent.room (h : Parent p u z x) (valid : Post.validate p z j = some (stop,last)) :
    Post.room u = true := by
  simp only [Post.validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at valid
  have space := valid.choose_spec.1.2
  have same : hole z = hole u := by
    funext i
    simp only [hole,store,h.same.1,h.same.2.1,h.frame]
  rwa [Post.room,same] at space

theorem Parent.offered [Meaning] (h : Parent p u z x)
    (valid : Post.validate p z j = some (stop,last))
    (issued : Issued p f decl u z x) (both : (o 0 && o 1) = true)
    (run : Relay.run p (request cells x 0) 4 7 (echo cells x 0) root.budget z =
      some (child,w)) : offer p o u = some (z,child) := by
  obtain ⟨read,mem,_⟩ := remembered h.frame h.free h.cursor h.ok
  have clear : parentClear u.aux = true := by rw [h.frame]; rfl
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp both
  simp [offer,read,mem,h.ok,clear,h.room valid,issued.actual o one two,run,guard]

theorem Parent.converted {yes : Bool} (h : Parent p u z x)
    (valid : Post.validate p z (Post.selected yes) = some (stop,last)) (a : Table) :
    let j := Post.selected yes
    convert p (Mutex.Accept.back z j) = some (Post.suspended z j stop) ∧
    Post.Path p j (Mutex.Accept.back z j).ctrl stop last := by
  intro j
  obtain ⟨_,_,free,mem,answer,other⟩ := resumed h.path h.free j
  obtain ⟨path,_,_,first,_⟩ := Post.parts a free answer
    (fun i ne => (other i ne).trans (congrFun h.frame i)) valid
  obtain ⟨read,memory,range,pos,_⟩ := remembered h.frame h.free h.cursor h.ok
  obtain ⟨eq,changed⟩ := carried (x := x) u j h.same.2.1
  have clean : parentClear (Mutex.Accept.back z j).aux = true := by
    unfold Mutex.Accept.back
    rw [h.same.1]; rfl
  have mu : (Mutex.Accept.back z j).aux 12 = some (.shared (.mutex 1)) :=
    (other 12 (by decide)).trans (by rw [h.frame];rfl)
  have atom : (Mutex.Accept.back z j).aux 17 = some (.shared (.atomic 2)) :=
    (other 17 (by decide)).trans (by rw [h.frame];rfl)
  have fid : (Mutex.Accept.back z j).ctrl.live.fid = 10 := h.fid
  refine ⟨?_,path⟩
  simp [convert,eq,read,changed,fid,clean,memory,range,pos,mu,atom,answer,guard]
  cases yes <;> exact first

#print axioms Parent.same
#print axioms Parent.room
#print axioms Parent.offered
#print axioms Parent.converted
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
