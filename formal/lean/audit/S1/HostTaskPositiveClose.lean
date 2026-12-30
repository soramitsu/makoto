import HostTaskPositiveTrace
import EchoPoolListener

/-! Leave the accept loop when the positive limit has been reached.
    The loop test and the path into the wait loop are silent. Only the
    close call between them may inspect the host tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}

structure Limit where
  cap : Int
  count : Int
  fd : Int

def reached (q : Start) : Option Limit := do
  let cap ← limit q
  let some (Raw.Full.Value.node (.number n .U64) []) := (store q).locals[22]? | none
  let some (Raw.Full.Value.node (.number fd .I64) []) := (store q).locals[5]? | none
  guard (decide (cap ≤ n ∧ n < 2^64 ∧ 0 ≤ fd) && Raw.Data.inRange .I64 fd &&
    (store q).locals[21]? == some (number 1 .U64))
  return ⟨cap,n,fd⟩

def same (q : Start) (a : Limit) :=
  (store q).locals[3]? == some (number a.cap .U64) &&
    (store q).locals[22]? == some (number a.count .U64) &&
    (store q).locals[5]? == some (number a.fd .I64) &&
    (store q).locals[21]? == some (number 1 .U64)

def found (q : Start) : Bool :=
  match q.ctrl.live.stack with
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (⟨.Call (some 44) (.Fn 28) [.Value (.Copy 5)] [],65,_⟩,_) => true
    | _ => false
  | _ => false

def readyClose (p : Schema.Program) (f : Func) (q : Start) (a : Limit) :=
  active q && same q a && found q && (store q).locals[24]? == some (bit true) &&
    available (store q) 44 && (store q).tickets.isEmpty &&
    Worker.Joint.Listener.accepts p f &&
    Machine.marked p Worker.Joint.Listener.close &&
    !HostReserve.marked p Worker.Joint.Listener.close &&
    !HostBox.marked p Worker.Joint.Listener.close

def exitSites : List Nat := [32,0,32,33,34,35,36,0,38,39]
def waitSites : List Nat := [66,67,67,0,67]

def answerAt (q : Start) (a : Limit) :=
  EchoParent.status q.data.host.tape (Worker.Joint.Listener.net a.fd)

def closedSlots (u : Start) (a : Limit) (x : Int) :=
  active u && same u a && place Raw.machine u.ctrl.live.stack == 68 &&
    (store u).locals[44]? == some (number x .I64) &&
    (store u).locals[45]? == some (number x .I64)

def close (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Start := do
  guard (active q && Listener.header q)
  let a ← reached q
  let f ← p.fns[10]?
  let r ← steps b p f exitSites q
  guard (readyClose p f r a && r.ctrl.ticks == q.ctrl.ticks+7)
  let t ← runPathAt b p f [65] r
  let u ← steps b p f waitSites t
  guard (closedSlots u a (answerAt q a) && u.ctrl.ticks == q.ctrl.ticks+11)
  return u

variable {a : Limit}

structure Met (q : Start) (a : Limit) : Prop where
  bounds : 0 < a.cap ∧ a.cap ≤ a.count ∧ a.count < 2^64
  socket : 0 ≤ a.fd ∧ Raw.Data.inRange .I64 a.fd = true
  values : same q a = true

theorem met (ok : reached q = some a) : Met q a := by
  simp only [reached,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,lim,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i n count
  split at ok <;> try contradiction
  rename_i fd socket
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨⟨⟨lo,hi,nonneg⟩,signed⟩,id⟩,rfl⟩ := ok
  obtain ⟨cap,pos,_⟩ := positive lim
  refine ⟨⟨pos,lo,hi⟩,⟨nonneg,signed⟩,?_⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨cap,count⟩,socket⟩,beq_iff_eq.mp id⟩

theorem untouched (ok : same q a = true) :
    (store q).locals[3]? = some (number a.cap .U64) ∧
    (store q).locals[22]? = some (number a.count .U64) ∧
    (store q).locals[5]? = some (number a.fd .I64) ∧
    (store q).locals[21]? = some (number 1 .U64) := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

#print axioms met
#print axioms untouched

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
