import HostWorkerCoopPrice

/-! Every slot must have an answer or a checked reason. A nonzero
    price has a witness at a real live slot with no current answer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

def Trigger (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (fee : Nat) :=
  ∃ i tag w k, s.pool.tasks.read i = some (.live tag w) ∧
    answered p b d m s i w = false ∧ fee = k+1 ∧ Reason p b d high m s i w k

def Reviewed (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine)
    (s : Joint) (fee : Nat) :=
  ∀ i tag w, s.pool.tasks.read i = some (.live tag w) →
    answered p b d m s i w = true ∨ ∃ k, k+1 ≤ fee ∧ Reason p b d high m s i w k

def bills (p : Schema.Program) (b d high : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  (List.range s.pool.tasks.next).map (price p b d high m s)

theorem scanned (rows : Roster s.pool)
    (hit : largest (bills p b d high m s) = some k) (bound : k ≤ fee) :
    Reviewed p b d high m s fee := by
  intro i tag w live
  obtain ⟨_,pay,le⟩ := (Refill.Automatic.bounded hit).1 (price p b d high m s i)
    (List.mem_map.mpr ⟨_,List.mem_range.mpr (rows.active live).2.1,rfl⟩)
  rcases priced live pay with ⟨_,done⟩ | ⟨_,j,rfl,why⟩
  · exact .inl done
  exact .inr ⟨j,by omega,why⟩

theorem triggered (hit : largest (bills p b d high m s) = some k) (pos : 0 < k) :
    Trigger p b d high m s k := by
  rcases (Refill.Automatic.bounded hit).2 with unpaid|mem
  · omega
  obtain ⟨i,_,pay⟩ := List.mem_map.mp mem
  cases live : s.pool.tasks.read i with
  | none => simp [price,live] at pay;omega
  | some slot =>
    cases slot with
    | done => simp [price,live] at pay;omega
    | live tag w =>
      rcases priced live pay with ⟨nil,_⟩ | ⟨miss,j,rfl,why⟩
      · omega
      exact ⟨i,tag,w,j,live,miss,rfl,why⟩

theorem inspected (ok : survey p b d high m (n+1) s = some fee) :
    ∃ here later, largest (bills p b d high m s) = some here ∧
      (0 < here ∨ zero p d m s = true ∨ (moves p b d m s).isEmpty = false) ∧
      largest ((moves p b d m s).map (survey p b d high m n)) = some later ∧
      fee = max here later := by
  simp only [survey,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨x,left,_,pass,y,right,rfl⟩ := ok
  exact ⟨x,y,left,or_assoc.mp pass,right,rfl⟩

#print axioms scanned
#print axioms triggered
#print axioms inspected
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
