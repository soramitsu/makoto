import HostTaskRoundMix
import HostTaskRoundSelect

/-! Check parent rounds and worker turns in the supplied order.
    The driver consumes the previous parent history even after a worker
    runs. Completion determines the exact table at each cut. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

variable {ds : History} {es xs ys : List Event}

def runMix (m : Mutex.Machine) (r : Mutex.Table) (ds : History) : List Event → Option Mutex.Table
  | [] => some r
  | .parent yes missed :: rest =>
    (round m r (ending ⟨0,0,0⟩ ds) yes missed).bind fun t =>
      runMix m t (ds ++ [(yes,missed)]) rest
  | .worker i :: rest => (selectWorker m r i).bind fun t => runMix m t ds rest

theorem replayMix (ok : runMix m r ds es = some t) : Mixed m r ds es t := by
  induction es generalizing r ds with
  | nil =>
    simp only [runMix,Option.some.injEq] at ok
    subst t
    exact .stop
  | cons e es ih =>
    cases e with
    | parent yes missed =>
      obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp ok
      exact .parent (issued first) (ih rest)
    | worker i =>
      obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp ok
      exact .worker (selectedWorker first) (ih rest)

theorem account_append : account ds (xs ++ ys) = account (account ds xs) ys := by
  induction xs generalizing ds with
  | nil => rfl
  | cons e xs ih => cases e <;> simp only [List.cons_append,account,ih]

theorem runMix_append : runMix m r ds (xs ++ ys) =
    (runMix m r ds xs).bind (fun z => runMix m z (account ds xs) ys) := by
  induction xs generalizing r ds with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp only [List.cons_append,runMix,account,ih,Option.bind_assoc]

theorem runMix_cut (ok : runMix m r ds (xs ++ ys) = some t) (inv : Inventory r ds) :
    ∃ mid, runMix m r ds xs = some mid ∧ Inventory mid (account ds xs) ∧
      runMix m mid (account ds xs) ys = some t ∧
      Tasks.Reachable m (.running r) (.running mid) ∧
      Tasks.Reachable m (.running mid) (.running t) ∧
      ∀ z, runMix m r ds xs = some z → z = mid := by
  rw [runMix_append] at ok
  obtain ⟨mid,front,back⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨mid,front,(replayMix front).preserved inv,back,(replayMix front).run,
    (replayMix back).run,?_⟩
  intro other h
  exact Option.some.inj (h.symm.trans front)


#print axioms replayMix
#print axioms account_append
#print axioms runMix_append
#print axioms runMix_cut
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
