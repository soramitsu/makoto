import HostParentFrame
import HostCellEntryOwners

/-! Count ordinary owners across all active and saved frames.
    The cursor counts draws, including refusals. Only grants may
    account for new live or retired identities. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
namespace Parent

variable {p : Schema.Program} {f : Func} {body : Raw.Block} {l : Raw.Loop}
    {fd : Int} {cap n : Nat} {v w : Mutex.Start} {c : Raw.Config Raw.Window}
    {s : Store} {worker : Raw.Budget} {m : Mutex.Machine}

open Makoto.S1.Cooperative.Network
open HostReserve.VC (actual)
variable {obs : Machine.Obs} {a : HostBox.Request obs} {q : Node obs}
    {d : Driver obs} {bs : List UInt8} {ids : List Nat}
    {drivers : Coverage.Drivers} {fid : Nat} {u : HostBox.Memory obs}

structure Issued (p : Schema.Program) (a : HostBox.Request obs) (u : HostBox.Memory obs) : Prop where
  typed : Calls.shape p u.host.calls = true
  distinct : (Calls.engine.books u.host.calls ++ u.stock).Nodup
  cursor : a.next ≤ u.next
  exactCount : BoxOracle.grants a.oracle u.next = BoxOracle.grants a.oracle a.next +
    (Calls.engine.books u.host.calls).length
  empty : Calls.engine.books u.host.calls = [] ↔
    BoxOracle.grants a.oracle u.next = BoxOracle.grants a.oracle a.next

theorem issued (typed : Calls.shape p u.host.calls = true) (empty : a.args = [])
    (inv : Entry.Inventory a f s u) : Issued p a u := by
  obtain ⟨cursor,distinct,names,_,count,perm⟩ := inv
  rw [empty] at perm
  change (Calls.engine.books u.host.calls).Perm ([] ++ names) at perm
  rw [List.nil_append] at perm
  rw [← perm.length_eq] at count
  refine ⟨typed,distinct,cursor,count,?_⟩
  rw [count,← List.length_eq_zero_iff]
  omega

theorem clean (h : Issued p a u) (same : u.next = a.next) :
    Calls.engine.gone u.host.calls = [] ∧ Calls.engine.owned u.host.calls = [] := by
  have no := h.empty.mpr (by rw [same])
  exact List.append_eq_nil_iff.mp no

theorem before (h : Entry.Opening p a q f c s) (empty : a.args = [])
    {z : Raw.Config Raw.Window}
    (path : Live Raw.machine (Entry.engine obs a.oracle) p f a.budget n c
      (HostBox.start a f s) z u) : Issued p a u := by
  have init := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) h.prepared
  have unique : ((Entry.engine obs a.oracle).books (HostBox.start a f s)).Nodup :=
    HostBox.fresh (by rw [init.1]; exact init.2) a.oracle a.next a.fuel
  have shape : (Entry.engine obs a.oracle).shape p f (HostBox.start a f s) = true := by
    change Calls.engine.shape p f (Calls.boot f a.fid s a.budget a.input) = true
    rw [Calls.bootShape h.function]
    exact (Calls.prepared h.prepared).2.2.2.2.2
  exact issued (preserved (HostReserve.lawful obs a.oracle) path shape unique).1.1
    empty (h.inventory path).1

theorem handed (h : Entry.Opening p a q f c s) (empty : a.args = []) :
    Issued p a q.data := by
  obtain ⟨_,_,_,path⟩ := h.arrived
  exact before h empty path

#print axioms issued
#print axioms clean
#print axioms before
#print axioms handed
end Parent
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
