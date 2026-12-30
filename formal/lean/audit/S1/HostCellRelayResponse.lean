import HostCellRelayRetry
import HostCellRelayDescriptor

/-! Read the accept responses from the ordinary path itself. Require
    a matching checked copy or an interpreter-confirmed cutoff. A
    malformed log or short scan does not classify the entry. -/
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

inductive Reply where
  | grant (socket : Int) (z : Start)
  | retry (error second : Int)

def classify (p : Schema.Program) (u : Start) : Constructor.Entry.Transcript.Log → Option Reply
  | [(a,x)] => do
    guard (a.call.op == .accept && accepted u x.status)
    let z ← checkPath p u
    return .grant x.status z
  | [(a,x),(b,y)] => do
    guard (a.call.op == .accept && b.call.op == .accept && decide (x.status < 0) &&
      decide (y.status ≠ 0) && cutoff p u y.status)
    return .retry x.status y.status
  | _ => none

def scan (p : Schema.Program) (f : Func) (n : Nat) (q : Start) :
    Option (List Nat × Start × Reply) := do
  guard (Mutex.Accept.vacant q.data)
  let (xs,u) ← walk p f n q
  let reply ← classify p u (Suffix.seen root.budget p f xs q)
  return (xs,u,reply)

variable {reply : Reply}

def First (log : Constructor.Entry.Transcript.Log) (socket : Int) :=
  ∃ a x, log = [(a,x)] ∧ a.call.op = .accept ∧ x.status = socket ∧ 0 < socket

def Again (log : Constructor.Entry.Transcript.Log) (err second : Int) :=
  ∃ a x b y, log = [(a,x),(b,y)] ∧ a.call.op = .accept ∧ b.call.op = .accept ∧
    x.status = err ∧ y.status = second ∧ err < 0 ∧ second ≠ 0

theorem first {log : Constructor.Entry.Transcript.Log} {x : Int} {z : Start}
    (ok : classify p u log = some (.grant x z)) :
    First log x ∧ accepted u x = true ∧ checkPath p u = some z := by
  unfold classify at ok
  split at ok
  · rename_i a ans
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
      beq_iff_eq,Option.pure_def,Option.some.injEq,Reply.grant.injEq] at ok
    obtain ⟨_,⟨op,yes⟩,_,path,rfl,rfl⟩ := ok
    refine ⟨⟨_,_,rfl,op,rfl,?_⟩,yes,path⟩
    simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at yes
    exact yes.1.1.1.1.1.1.1.1
  · simp [Option.bind_eq_some_iff] at ok
  · contradiction

theorem again {log : Constructor.Entry.Transcript.Log} {e y : Int}
    (ok : classify p u log = some (.retry e y)) :
    Again log e y ∧ cutoff p u y = true := by
  unfold classify at ok
  split at ok
  · simp [Option.bind_eq_some_iff] at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq,Option.pure_def,Option.some.injEq,Reply.retry.injEq] at ok
    obtain ⟨_,⟨⟨⟨⟨a,b⟩,neg⟩,other⟩,stop⟩,rfl,rfl⟩ := ok
    exact ⟨⟨_,_,_,_,rfl,a,b,rfl,rfl,neg,other⟩,stop⟩
  · contradiction

theorem scanned (ok : scan p f n q = some (xs,u,reply)) :
    Mutex.Accept.vacant q.data = true ∧ walk p f n q = some (xs,u) ∧
    classify p u (Suffix.seen root.budget p f xs q) = some reply := by
  simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,free,_,_,path,_,hit,rfl,rfl,rfl⟩ := ok
  exact ⟨free,path,hit⟩

#print axioms first
#print axioms again
#print axioms scanned
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
