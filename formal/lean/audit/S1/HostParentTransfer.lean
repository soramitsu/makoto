import HostParentInventory
import HostCellEntryTrail

/-! The ordinary prefix may stop at any function, including
    inside a nested caller. All frames combined account for the
    grants issued up to that point and the handoff itself. -/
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

def Transfer (p : Schema.Program) (a : HostBox.Request obs) (d : Driver obs) (q : Node obs) :=
  Issued p a q.data ∧ ∃ f c t, Entry.Opening p a q f c t ∧
    ∀ n z u, Entry.Reach p f a d (Entry.origin a f c t) (.core n z u) → Issued p a u ∧
      Entry.Reach p f a d (.core n z u) (.jobs (Tasks.initial a.fid q))

theorem transfer (h : Entry.Opening p a q f c s) (empty : a.args = []) :
    Transfer p a d q := by
  refine ⟨handed h empty,f,c,s,h,?_⟩
  intro n z u path
  obtain ⟨_,_,_,live⟩ := h.trail path
  exact ⟨before h empty live,(h.preserves path).2.2.2⟩

def Origin (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) (fid : Nat) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ q, Dispatch.read bs (actual a oracle tape) = .handoff q →
      fid ∈ ids ∧ Transfer p (actual a oracle tape) (drivers obs a) q

theorem initial (proof : Typed.Clock.Package.Main bs p ids drivers fid) :
    Origin bs p ids drivers fid := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  obtain ⟨mem,_,_,_,_,arrived,_⟩ := classified
  exact ⟨mem,transfer arrived rfl⟩

#print axioms transfer
#print axioms initial
end Parent
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
