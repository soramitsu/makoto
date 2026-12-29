import HostCellFiniteId
import HostCellAtLaunch
import HostCellVisit

/-! The decimal limit is one. Both the limit and the scheduler's
    nonzero parent identifier must survive the first accept. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def seedSites : List Nat := [29,0,30,31,32,32,0,32]
def readSites : List Nat := [33,34,35,36,0,38,0,40,41,42,43,0,45,46,47,0,49]

def slots (q : Start) (n : Nat) : Bool :=
  let s := store q
  decide (47 < s.locals.length) && s.locals.all (fun v => v.owners.isEmpty) && s.tickets.isEmpty &&
    s.locals[3]? == some (number 1 .U64) && s.locals[5]? == some (number 1 .I64) &&
    s.locals[21]? == some (number 1 .U64) && s.locals[22]? == some (number n .U64) &&
    available s 26 && available s 44

variable {p : Schema.Program} {f : Func} {q h a z : Start} {n : Nat}

theorem loopValues (ok : slots q n = true) (typed : Raw.Data.inRange .U64 n = true) :
    EchoParent.Poll (store q) 1 1 1 n ∧ Worker.Joint.Listener.Late (store q) := by
  simp only [slots,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.isEmpty_iff,
    List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨size,owner⟩,tickets⟩,cap⟩,listener⟩,wake⟩,count⟩,free⟩,late⟩ := ok
  exact ⟨⟨⟨⟨by omega,fun i v slot => owner v (List.mem_of_getElem? slot)⟩,by omega,tickets⟩,
    by decide,by decide,cap,listener,wake,count,typed,free⟩,size,late⟩

def acceptOne (p : Schema.Program) (f : Func) (q : Start) : Option (Start × Start × Start) := do
  let t ← identify p scheduler q
  let h ← runPathAt budget p f seedSites t
  guard (atLoop h 0 92 && slots h 0 && h.data.host.world.history.length == 3)
  let a ← runPathAt budget p f readSites h
  guard (atLoop a 10 105 && slots a 1 && a.data.host.world.history.length == 4 &&
    (store a).locals[26]? == some (number 1 .I64) &&
    (store a).locals[27]? == some (number 1 .I64) && sharedCopy a &&
    [31,32,33,34,35].all (hole a))
  let z ← route p budget a EchoShared.launch
  guard (z.ctrl.ticks == 110 && hole z 35 && place Raw.machine z.ctrl.live.stack == 55)
  return (h,a,z)

structure Accepted (p : Schema.Program) (f : Func) (q h a z : Start) : Prop where
  entry : Current p f q
  routes : ∀ o, RouteAt budget p f o seedSites (after q scheduler p) h ∧
    RouteAt budget p f o readSites h a
  header : InLoop h 0 92
  initial : EchoParent.Poll (store h) 1 1 1 0
  before : h.data.host.world.history.length = 3
  atCopy : InLoop a 10 105
  poll : EchoParent.Poll (store a) 1 1 1 1
  late : Worker.Joint.Listener.Late (store a)
  afterNet : a.data.host.world.history.length = 4
  descriptor : (store a).locals[26]? = some (number 1 .I64)
  socket : (store a).locals[27]? = some (number 1 .I64)
  holes : ∀ i ∈ [31,32,33,34,35], hole a i = true
  separate : Separate a
  frame : a.aux = fixed
  cursor : a.data.next = 2
  visits : Visits p budget a EchoShared.launch z
  mem : z.data = a.data
  same : z.aux = a.aux
  step : z.ctrl.ticks = 110
  room : hole z 35 = true
  atResult : place Raw.machine z.ctrl.live.stack = 55

theorem accepted (init : Current p f q) (ok : acceptOne p f q = some (h,a,z)) :
    Accepted p f q h a z := by
  obtain ⟨_,read,_,_,_,_,_,_,cursor,_,fixedFrame,free⟩ := init.identity scheduler
  simp only [acceptOne,read,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,seed,_,top,_,net,_,copy,_,path,_,out,rfl,rfl,rfl⟩ := ok
  simp only [Bool.and_eq_true,beq_iff_eq] at top out
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at copy
  obtain ⟨⟨atTop,start⟩,prior⟩ := top
  obtain ⟨⟨⟨⟨⟨⟨atEnd,last⟩,later⟩,got⟩,sock⟩,_⟩,holes⟩ := copy
  have early := tracedAt fixedFrame free seed
  obtain ⟨_,sep,aux,next,_⟩ := (early grant).result
  have second := tracedAt (aux.trans fixedFrame) sep net
  obtain ⟨_,clean,frame,now,_⟩ := (second grant).result
  obtain ⟨steps,mem,same⟩ := visited path
  have done := loopValues last (by decide)
  exact ⟨init,fun o => ⟨early o,second o⟩,position atTop,(loopValues start (by decide)).1,
    prior,position atEnd,done.1,done.2,later,got,sock,holes,clean,frame.trans (aux.trans fixedFrame),
    now.trans (next.trans (cursor.trans init.cursor)),steps,mem,same,out.1.1,out.1.2,out.2⟩

#print axioms loopValues
#print axioms accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
