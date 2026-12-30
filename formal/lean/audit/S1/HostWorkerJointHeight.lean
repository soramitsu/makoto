import HostWorkerJointExact

/-! Accessibility of successful moves gives a uniform bound when
    every reached task table is ready. The bound comes from the
    finite successor list, with no scheduling priority assumption. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}
variable {xs : List Nat} {choice : Choice}

def Next (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (t s : Joint) :=
  ∃ k, step p b d m s k = some t

def AllReady (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  ∀ ks t, Trace p b d m s ks t → Ready p b d m t

theorem longer (checked : Tree.finish p b d m n s = true) (le : n ≤ k) :
    Tree.finish p b d m k s = true := by
  induction n generalizing k s with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [Tree.finish,Bool.and_eq_true,List.all_eq_true] at checked ⊢
      exact ⟨checked.1,fun t mem => ih (checked.2 t mem) (by omega)⟩

theorem common {nodes : List Joint}
    (each : ∀ t ∈ nodes, ∃ k, Tree.finish p b d m k t = true) :
    ∃ n, ∀ t ∈ nodes, Tree.finish p b d m n t = true := by
  induction nodes with
  | nil => exact ⟨0,by simp⟩
  | cons t nodes ih =>
    obtain ⟨⟨k,head⟩,rest⟩ := List.forall_mem_cons.mp each
    obtain ⟨n,tail⟩ := ih rest
    exact ⟨max k n,List.forall_mem_cons.mpr ⟨longer head (Nat.le_max_left _ _),
      fun u mem => longer (tail u mem) (Nat.le_max_right _ _)⟩⟩

theorem finite (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (checked : Tree.finish p b d m n s = true) :
    Acc (Next p b d m) s := by
  induction n generalizing s xs with
  | zero => contradiction
  | succ n ih =>
    constructor
    rintro t ⟨k,hit⟩
    exact ih ((taken origin hit).paid law paid).1 ((descend origin paid.rows checked).2 k t hit)

theorem uniform (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (all : AllReady p b d m s) (acc : Acc (Next p b d m) s) :
    ∃ n, Tree.finish p b d m n s = true := by
  induction acc generalizing xs with
  | intro s _ ih =>
    have each : ∀ t ∈ moves p b d m s, ∃ k, Tree.finish p b d m k t = true := by
      intro t mem
      obtain ⟨k,hit,event⟩ := picked origin mem
      exact ih t ⟨k,hit⟩ (event.paid law paid).1
        (fun ks u run => all (k::ks) u (.move hit event run))
    obtain ⟨n,good⟩ := common each
    exact ⟨n+1,assemble origin paid.rows (all [] s .done) good⟩

#print axioms longer
#print axioms common
#print axioms finite
#print axioms uniform
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
