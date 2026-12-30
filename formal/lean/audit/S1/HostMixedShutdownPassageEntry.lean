import HostMixedShutdownPassageFirst
import HostMixedPollingPoolInitial
import HostMixedListenMinimum

/-! After the two successful publications the listener is at
    site 25, with the counter initialized to zero. The first
    turn reaches the header and spends no host reply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

theorem positive {rs : Machine.Tape emptyObs}
    (ok : enough fd cap n total rs = true) : 0 < cap := by
  induction n generalizing total rs with
  | zero => exact (of_decide_eq_true ok : 0 < cap ∧ cap ≤ total).1
  | succ n ih =>
    unfold enough at ok
    split at ok
    · omega
    split at ok
    · exact ih ok
    exact ih (Bool.and_eq_true_iff.mp ok).1

theorem afterSetup (ctx : Context p req r x q addr cap) (source : checked p worker slice = true)
    (lower : Minimum.checked p = true) (good : 0 ≤ descriptor x addr)
    (made : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (ok : enough (descriptor x addr) cap n 0 (node req r x q addr y).data.host.tape = true) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let a := parentAt (node req r x q addr y) job (Decision.code r x q)
    RouteBound p m a (5*n+2) := by
  intro m a
  have ready : Capacity.ready p = true := by
    simp only [checked,Bool.and_eq_true] at source
    exact source.1.1.1.1.1.1.1.1.1
  obtain ⟨l,src,_,_⟩ := observed ctx source
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨_,loop,_,_,start⟩ := Capacity.enterAt ctx ready good made mk level
  cases Option.some.inj (loop.symm.trans src.loop)
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks + 10
    have paid := Minimum.bound ctx lower made
    omega
  have pos := positive ok
  let u := headerAt a (Decision.code r x q) l a.ctrl.ticks cap
  have dispatch : m.dispatch a = .next u := by
    have wide := src.wide
    have paid : a.ctrl.ticks + 7 ≤ Listener.allowance minimum slice a :=
      Nat.le_trans (Nat.add_le_add_left (by omega : 7 ≤ slice) _) (Nat.le_max_right _ _)
    exact (start.dispatch (minimum := minimum) (slice := slice) (worker := worker)
      (b := caller) (o := o) (m := OptionStep.returning p level minimum slice worker
        (Clock.renew p service minimum slice worker))).trans
      ((if_pos ⟨late,by omega⟩).trans (if_pos paid))
  have site : Again.atPC a = 25 := by
    obtain ⟨_,h⟩ := layout.test
    have atTest : a.ctrl = OptionStep.frame (Decision.code r x q) 17 a.ctrl.ticks := rfl
    rw [Again.atPC,atTest]
    simp [OptionStep.frame,Raw.Full.place,Raw.machine,Raw.advance,h]
  refine .localStep (by rw [site];decide) dispatch ?_
  obtain ⟨base,live,_⟩ := Capacity.start ctx layout good made mk
  have here : InLoop p r.parent (Decision.code r x q) l (descriptor x addr) cap u :=
    ⟨a,_,_,true,base,Empty.initial live layout,rfl⟩
  obtain ⟨_,_,_,copy⟩ := Shutdown.Source.verified src.finish layout.fn layout.program
  obtain ⟨_,index,_⟩ := (Option.any_eq_true ..).mp copy
  have enoughSpace := (List.getElem?_eq_some_iff.mp index).choose
  have blank : Blank (store u) := (blankStart ctx layout made mk (by omega)).header cap
  have slots : LateSlots r.parent u := (LateSlots.fromParent ctx layout made mk).seed
  have paid : 38 ≤ u.ctrl.ticks := by
    change 38 ≤ a.ctrl.ticks + Capacity.cost cap + 3
    omega
  exact src.first here blank slots paid ok

#print axioms positive
#print axioms afterSetup
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
