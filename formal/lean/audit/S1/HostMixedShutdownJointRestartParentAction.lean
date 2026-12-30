import HostMixedShutdownJointRestartParent

/-! Lift the phase computation to the response and progress
    judgments used by the existing joint-prefix checker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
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

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

theorem Parent.responds (h : Parent p level minimum slice worker m j)
    :
    Signal.Tree.answered p worker (clock level minimum slice j) m j 1 v = true := by
  simp only [Signal.Tree.answered,beq_self_eq_true,Bool.true_and,Bool.or_eq_true,
    Option.isSome_iff_exists,List.all_eq_true]
  cases h with
  | moves runs =>
    right
    intro yes _
    obtain ⟨_,go⟩ := runs yes
    exact ⟨_,go⟩
  | waits _ _ ok => exact .inl (.inl (.inr (.inl (.inr ok))))
  | exits done => exact .inl (.inl (.inr (.inl (.inl done))))

theorem Parent.progress (h : Parent p level minimum slice worker m j) :
    Signal.zero p (clock level minimum slice j) m j = true ∨
      ∃ k u, Signal.step p worker (clock level minimum slice j) m j k = some u := by
  cases h with
  | moves runs =>
    obtain ⟨_,go⟩ := runs false
    exact .inr ⟨.select 1 false,_,go⟩
  | waits _ _ ok =>
    obtain ⟨_,go⟩ := ok
    exact .inr ⟨.park 0,_,go⟩
  | exits done => exact .inl done

theorem Parent.continueAt (h : Parent p level minimum slice worker m j)
    (origin : Signal.Origins p worker m) (hit : Signal.turn p worker m j 1 yes = some u) :
    ∃ w, u = withParent j w := by
  obtain ⟨_,_,_,slot,free,fire⟩ := Signal.ordinary origin hit
  cases h with
  | moves runs =>
    obtain ⟨w,go⟩ := runs yes
    exact ⟨w,Option.some.inj (hit.symm.trans go)⟩
  | waits live pc _ =>
    cases Option.some.inj (slot.symm.trans live)
    exact ((free rfl).2 pc).elim
  | exits done => exact (Projection.noReturn slot fire done).elim

#print axioms Parent.responds
#print axioms Parent.progress
#print axioms Parent.continueAt
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
