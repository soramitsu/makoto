import HostMixedShutdownPassageGrantPreserve

/-! The actual published pool starts at site 25, before
    any drain action. No initial credit is required. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
open Listener.Positive (codes)
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

local notation "budget" => clock level minimum slice j
local notation "answered" => Signal.Tree.answered p worker budget m j 1
local notation "mainOK" => Signal.Tree.answered p worker budget system j 1

open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8}

local notation "configured" => model p req service req.budget.depth minimum slice worker

theorem fresh (states : ListenerState p worker m j n)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (site : Again.atPC v = 25) :
    Supported p m j n := by
  rcases states.phase with done|before
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,slot,_,phase⟩ := done
    cases Option.some.inj (slot.symm.trans live)
    unfold Again.atPC at site
    cases phase with
    | poll h => rw [h.ctrl] at site; exact False.elim ((by decide : 68 ≠ 25) site)
    | test h => rw [h.ctrl] at site; exact False.elim ((by decide : 69 ≠ 25) site)
    | park h => rw [h.ctrl] at site; exact False.elim ((by decide : 72 ≠ 25) site)
    | exit h => rw [h.ctrl] at site; exact False.elim ((by decide : 71 ≠ 25) site)
  exact .inr before

def AtTest (p : Schema.Program) (req : HostBox.Request emptyObs) (v : Mutex.Start) :=
  ∀ z, readSetup p req v = some z → Again.atPC (parentAt v z.job z.body) = 25

theorem tested (ctx : Context p (reader req) r x q addr cap)
    (ok : checked p worker slice = true) :
    AtTest p req (Publication.listener req r x q addr y) := by
  intro z read
  unfold readSetup at read
  cases mk : make p req.budget (Publication.listener req r x q addr y) with
  | none => simp [mk] at read
  | some job =>
    have fields := Publication.readSlots ctx ok mk
    unfold readSetup at fields
    cases Option.some.inj (read.symm.trans fields)
    obtain ⟨_,src,_⟩ := observed ctx ok
    obtain ⟨_,layout⟩ := src.shape
    obtain ⟨_,h⟩ := layout.test
    let a := parentAt (Publication.listener req r x q addr y) job (Decision.code r x q)
    have atSite : a.ctrl = OptionStep.frame (Decision.code r x q) 17 a.ctrl.ticks := rfl
    change Again.atPC a = 25
    rw [Again.atPC,atSite]
    simp [OptionStep.frame,Raw.Full.place,Raw.machine,Raw.advance,h]

theorem atTest (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (hit : Dispatch.start p req = .handoff v) :
    AtTest p req v := by
  simp only [Publication.checked,Bool.and_eq_true] at ok
  have start : TracePrefix.Covers (AtTest p req) (Dispatch.start p req) := by
    apply TracePrefix.start source ok.1.1 id args depth
    intro r x q addr cap ctx good y filled _ time _
    exact tested ctx ok.2
  rw [hit] at start
  exact start

#print axioms fresh
#print axioms tested
#print axioms atTest
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
