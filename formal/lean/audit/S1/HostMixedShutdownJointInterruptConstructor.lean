import HostMixedShutdownJointInterrupt

/-! The park continuation can be installed beneath the real constructor
    and shared-heap wrappers. The decoded intrinsic at 37 is TaskPark,
    excluding both synchronization constructors, and its operand is a
    literal, excluding the taking wrapper. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

theorem selected {c : Listener.Positive.Ctrl} (ok : Listener.Positive.park p b v = some c) :
    v.ctrl.live.fid = 10 ∧ Again.atPC v = 72 ∧
    Constructor.current v = some ⟨37,72,48,.Const (.Int "18446744073709551615" .U64)⟩ := by
  obtain ⟨_,choice⟩ := (Listener.Positive.switched ok).choice
  have on := choice.on
  simp only [Listener.Positive.active,Bool.and_eq_true,beq_iff_eq] at on
  obtain ⟨win,rest,loc,next,stack,fetch⟩ := choice.site
  refine ⟨on.1.1.1.1.1.1.1.1,?_,?_⟩
  · simp only [Again.atPC,Raw.Full.place,stack,fetch]
    rfl
  simp only [Constructor.current,stack,fetch]
  rfl

theorem clear {c : Listener.Positive.Ctrl} (ok : Listener.Positive.park p b v = some c)
    (caller : Raw.Budget) :
    Constructor.make p caller v = none ∧ Constructor.wrapper p caller v = none := by
  obtain ⟨g,slot,_,sync,_⟩ := (Listener.Positive.switched ok).decl
  have site := (selected ok).2.2
  constructor
  · cases hit : Constructor.make p caller v with
    | none => rfl
    | some d =>
      obtain ⟨_,h,call,body⟩ := (Constructor.prepared hit).source
      have read := call.target
      have current : Constructor.current v = some d.atSite := by
        obtain ⟨_,_,_,_,stack,fetched⟩ := call.reads
        simp only [Constructor.current,stack,fetched]
        rfl
      have same := Option.some.inj (current.symm.trans site)
      rw [same] at read
      cases Option.some.inj (read.symm.trans slot)
      obtain ⟨_,_,_,types⟩ := body.layout
      cases kind : d.cell.kind <;> rw [kind] at types <;>
        simp [EchoShared.maker,sync] at types
  simp [Constructor.wrapper,site]

theorem through (p : Schema.Program) (level minimum slice : Nat) (worker caller : Raw.Budget)
    (o : Heap.Oracle) (m : Mutex.Machine) :
    Constructor.machine p caller o (driver p level minimum slice worker m) =
      driver p level minimum slice worker (Constructor.machine p caller o m) := by
  let eqn : ∀ v, (Constructor.machine p caller o (driver p level minimum slice worker m)).dispatch v =
      (driver p level minimum slice worker (Constructor.machine p caller o m)).dispatch v := by
    intro v
    cases hit : Listener.Positive.park p (time level minimum slice v) v with
    | some c =>
      obtain ⟨plain,wrap⟩ := clear hit caller
      simp only [Constructor.machine,Constructor.driver,Constructor.fallback,plain,wrap,driver]
    | none =>
      simp only [Constructor.machine,Constructor.driver,Constructor.fallback,driver,action,hit,
        Option.isSome_none,Bool.false_eq_true,if_false]
      split <;> first | rfl | split <;> rfl
  exact congrArg (fun d => Tasks.Machine.mk d m.wrap) (funext eqn)

#print axioms selected
#print axioms clear
#print axioms through
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
