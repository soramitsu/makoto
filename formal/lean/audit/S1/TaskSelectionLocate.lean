import TaskSelectionSupport
import TaskSelectionBisect

/-! The check on the actual worker bounds every schedule by fuel + 7.
    Use its proof to initialize both endpoints of the search. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}

variable {fallback : Nat} {test : Nat → Bool}

def locate (bytes : List UInt8) (obs : Obs) (b : Raw.Budget) (fuel : Nat)
    (test : Nat → Bool) := do
  let p ← GateRaw.Release.decode bytes
  let (i,fallback) ← TaskProgram.launch p
  guard (check p obs b fuel test)
  let ask := directRun p obs (request i b fuel) fallback test
  let k ← splitBound ask (fuel+7) 0 (fuel+7)
  return (p,i,fallback,k)

theorem adjacent (ok : program p (request i b fuel) obs false (accepted test) = true) :
    let ask := directRun p obs (request i b fuel) fallback test
    ∃ k, splitBound ask (fuel+7) 0 (fuel+7) = some (k+1) ∧ k < fuel+7 ∧
      ask k = some false ∧ ask (k+1) = some true := by
  classical
  have all := decided (fallback := fallback) ok
  obtain ⟨v,value⟩ := all (fuel+7)
  have yes := (verdict value).mpr (Fork.total (child ok)).2
  subst v
  obtain ⟨k,h,_,lt,l,r⟩ := between (lo := 0) (steps := fuel+7) all rfl value
    (by omega) (by omega)
  exact ⟨k,h,lt,l,r⟩

theorem located (read : GateRaw.Release.decode bytes = some p)
    (entry : TaskProgram.launch p = some (i,fallback))
    (good : check p obs b fuel test = true) :
    ∃ k, locate bytes obs b fuel test = some (p,i,fallback,k) ∧ 0 < k ∧ k ≤ fuel+7 ∧
      minimum bytes obs b fuel test k = some (p,i,fallback) := by
  have h := good
  simp only [check,entry,Bool.and_eq_true] at h
  obtain ⟨k,got,lt,left,right⟩ := adjacent (fallback := fallback) h.2
  refine ⟨k+1,?_,Nat.succ_pos _,lt,?_⟩
  · simp [locate,read,entry,good,guard,got]
  · simp [minimum,read,entry,good,guard,left,right]

#print axioms adjacent
#print axioms located
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
