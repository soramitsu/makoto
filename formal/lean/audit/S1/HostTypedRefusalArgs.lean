import HostTypedRefusalClone

/-! Recover the two moved source values from the decoded argument
    vector accepted by the actual child entry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace RefusalFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


open SharedCells
abbrev pair : EchoParent.Cells := Worker.Joint.Single.cells
variable {s t : S1.Frame} {args : List S1.Value} {x y : Int}

theorem read (hit : S1.operands s [.copy 27,.move 32,.move 34,.copy 21] = some (args,t)) :
    args[0]? = s 27 ∧ args[1]? = s 32 ∧ args[2]? = s 34 ∧ args[3]? = s 21 := by
  simp only [S1.operands,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨a,u,one,_,_,⟨b,v,two,_,_,⟨c,w,three,_,_,⟨d,z,four,_,_,⟨rfl,rfl⟩,
    rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩ := hit
  simp only [operand,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at one four
  obtain ⟨_,conn,rfl,rfl⟩ := one
  obtain ⟨left,rfl⟩ := taken two
  obtain ⟨right,rfl⟩ := taken three
  obtain ⟨_,limit,rfl,rfl⟩ := four
  have waiter := fetched limit
  simp [setSlot] at right waiter
  exact ⟨(fetched conn).symm,left.symm,right.symm,waiter.symm⟩

def Kept (s : S1.Frame) (x y : Int) :=
  EchoShared.holds s pair.mu pair.atom ∧ EchoShared.ready s ∧
  s 27 = some (S1.Value.num .i64 x) ∧ s 21 = some (S1.Value.num .u64 y)

theorem request {m k : Nat} {src : HostSpawn.Snapshot}
    {d : HostSpawn.Request} {u : S1.Frame}
    (first : EchoShared.putCopy o n 12 31 32 src.slots = some (m,s))
    (second : EchoShared.putCopy o m 17 33 34 s = some (k,u))
    (made : HostSpawn.Decoded.request f {src with slots := u} 35 14 EchoParent.captures = some d)
    (valid : Relay.received d 4 (Relay.echo pair x y) = true) : Kept src.slots x y := by
  have prepared := HostSpawn.Decoded.prepared made
  have child := (Relay.captured prepared valid).1
  obtain ⟨os,args,code,ran,get,_⟩ := prepared.arguments
  have ops : os = [.copy 27,.move 32,.move 34,.copy 21] := Option.some.inj code.symm
  rw [ops] at ran
  obtain ⟨conn,left,right,waiter⟩ := read ran
  obtain ⟨mu,hasMu,t1,temp1,rfl,rfl⟩ := copiedAt first
  obtain ⟨atom,hasAtom,t2,temp2,rfl,rfl⟩ := copiedAt second
  have one : some (SharedCells.wrapped pair.mu) = some (.shared mu) :=
    (congrFun child.symm 1).trans ((get 1).trans left)
  have two : some (SharedCells.wrapped pair.atom) = some (.shared atom) :=
    (congrFun child.symm 2).trans ((get 2).trans right)
  simp [setSlot] at hasAtom t2 temp2
  exact ⟨⟨hasMu.trans one.symm,hasAtom.trans two.symm⟩,⟨t1,temp1,t2,temp2⟩,
    (conn.symm.trans (get 0).symm).trans (congrFun child 0),
    (waiter.symm.trans (get 3).symm).trans (congrFun child 3)⟩

#print axioms read
#print axioms request
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
