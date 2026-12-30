import HostWorkerJointRelease

/-! A normal continuation excludes a simultaneous fault from the
    same slot, including a lock callback evaluated on the same cell.
    An invalid dispatch at a worker is allowed only at a verified
    notification with the source retirement proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster freshPool)
open Mutex.Accept.Continuous.Duration (ListenerRules)
variable {m : Mutex.Machine} {s t u : Joint} {w : Start} {d : Raw.Budget}
    {k : Choice} {ks : List Choice} {xs : List Nat}
    {minimum slice : Nat} {a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs}

variable {tag : Nat} {why : Raw.Full.Fault}

theorem exclusive {r : Table} (origin : Origins p b m)
    (next : Tasks.Fire m s.pool i tag (m.dispatch w) (.running r))
    (fault : Tasks.Fire m s.pool i tag (m.dispatch w) (.fault why)) : False := by
  have src := origin w
  generalize m.dispatch w = act at src next fault
  cases fault with
  | fault => cases next
  | @lockFault j ty call old oracle err found ran =>
    obtain ⟨_,data,_,rfl,rfl,rfl,_⟩ := src
    cases next with
    | withLock value result =>
      rw [found] at value
      cases value
      change Continuous.pay p (Nested.After.PostCount.allowance b data.node)
        data.request old = .error _ at ran
      change Continuous.pay p (Nested.After.PostCount.allowance b data.node)
        data.request old = .ok _ at result
      rw [ran] at result
      contradiction

theorem ordinaryClean (origin : Origins p b m)
    (live : s.pool.tasks.read i = some (.live tag w))
    (fire : Tasks.Fire m s.pool i tag (m.dispatch w) (.fault why))
    {g : Bool} (ok : turn p b m s i g = some t) : False := by
  obtain ⟨_,_,_,live',_,next⟩ := ordinary origin ok
  cases live.symm.trans live'
  exact exclusive origin next fire

theorem workerFault (origin : Origins p b m) (ready : Ready p b d m s)
    (other : i ≠ 1) (live : s.pool.tasks.read i = some (.live tag w))
    (fire : Tasks.Fire m s.pool i tag (m.dispatch w) (.fault why)) :
    why = .invalid ∧ ∃ t, notify p b m s i = some t ∧ Signalled p b m s i t := by
  have check := ready.1 i tag w live
  simp only [answered,suspended,beq_eq_false_iff_ne.mpr other,Bool.false_and,Bool.false_or,
    Bool.or_eq_true,Option.isSome_iff_exists,List.all_eq_true] at check
  rcases check with ⟨t,hit⟩|all
  · refine ⟨?_,t,hit,signalled hit⟩
    obtain ⟨_,_,_,_,slot,_⟩ := (signalled hit).issued
    cases live.symm.trans slot
    simp only [notify,live,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      bne_iff_ne] at hit
    obtain ⟨_,_,hit⟩ := hit
    split at hit <;> try contradiction
    rename_i h
    rw [h] at fire
    cases fire
    rfl
  have mem : false ∈ Segments.grants (m.dispatch w) := by
    cases m.dispatch w <;> simp [Segments.grants]
  obtain ⟨t,ok⟩ := all false mem
  exact (ordinaryClean origin live fire ok).elim


#print axioms exclusive
#print axioms ordinaryClean
#print axioms workerFault
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
