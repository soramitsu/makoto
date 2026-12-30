import HostMixedShutdownPublicationCounter

/-! The allocator policy decides the length of the forced prefix:
    two turns before the first refusal, five before the second,
    six before launch. No worker has been issued at any such cut. -/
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

namespace Publication
open Mutex.Accept
open Passage (parkPC retryPC)
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {cap total n added now : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {a : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {s t r₀ : Mutex.Table} {d : Raw.Budget}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

def granted (req service : HostBox.Request emptyObs) (v : Mutex.Start) :=
  Both.allows req service v.ctrl.ticks 1 0 && Both.allows req service v.ctrl.ticks 6 1

def cutoff (req service : HostBox.Request emptyObs) (v : Mutex.Start) :=
  if Both.allows req service v.ctrl.ticks 1 0 then 5 else 2

theorem issued (h : Context p req r x q addr cap) (ok : Counter.checked p = true)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth) :
    let v := node req r x q addr y
    let m := model p req service level minimum slice worker
    if granted req service v then
      Chain p worker m (freshTable v) 6 (Counter.launch v job (Decision.code r x q))
    else Refused p worker m (freshTable v) (cutoff req service v) := by
  intro v m
  obtain ⟨_,_,layout⟩ := Counter.layoutOK h ok
  have first := mutex (worker := worker) (level := level) (minimum := minimum)
    h layout.options filled mk wide depth
  have last := counter (worker := worker) (level := level) (minimum := minimum)
    h layout filled mk wide depth
  change (if Both.allows req service v.ctrl.ticks 1 0 then _ else _) at first
  change (if Both.allows req service v.ctrl.ticks 6 1 then _ else _) at last
  cases one : Both.allows req service v.ctrl.ticks 1 0 with
  | false =>
    simp only [granted,cutoff,one,Bool.false_and,Bool.false_eq_true,if_false] at first ⊢
    exact first
  | true =>
    rw [if_pos one] at first
    cases two : Both.allows req service v.ctrl.ticks 6 1 with
    | true =>
      rw [if_pos two] at last
      simp only [granted,one,two,Bool.and_self,if_true]
      exact first.append last
    | false =>
      simp only [granted,cutoff,one,two,Bool.and_false,Bool.false_eq_true,if_false,if_true] at last ⊢
      obtain ⟨u,rest,no⟩ := last
      exact ⟨u,first.append rest,no⟩

theorem failure (h : Context p req r x q addr cap) (ok : Counter.checked p = true)
    (id : req.fid = 10) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some job)
    (wide : 3 ≤ slice) (depth : req.budget.depth = service.budget.depth)
    (no : granted req service (node req r x q addr y) = false) :
    let v := node req r x q addr y
    let m := model p req service level minimum slice worker
    let bound := cutoff req service v + 1
    Runtime p req (serving p service level minimum slice worker .resuming) (.handoff v) ∧
      Tasks.Reachable m (.running (freshTable v)) (.exit (number 2 .U8)) ∧
      ¬ AllReady p level minimum slice worker m (Signal.fresh v) ∧
      Height p level minimum slice worker m (Signal.fresh v) bound ∧
      ¬ Infinite p level minimum slice worker m (Signal.fresh v) := by
  intro v m bound
  have steps := issued (worker := worker) (level := level) (minimum := minimum)
    h ok filled mk wide depth
  simp only [no,Bool.false_eq_true,if_false] at steps
  obtain ⟨exit,bad,stop⟩ := steps.result (level := level) (minimum := minimum)
    (slice := slice) installed
  refine ⟨?_,exit,bad,stop,stop.stops⟩
  obtain ⟨_,_,call,_⟩ := (Constructor.prepared mk).source
  apply (Both.schedule (mode := .resuming) (worker := worker) (level := level)
    (minimum := minimum) h ok id filled call.room mk wide depth).mpr
  intro one two
  exact False.elim (Bool.noConfusion (no.symm.trans (Bool.and_eq_true_iff.mpr ⟨one,two⟩)))

#print axioms issued
#print axioms failure
end Publication
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
