import HostGrantedFamilyActions
import HostGrantedFamilyCells

/-! The frozen grant policy is computed on the actual pair of
    task tables. Identify every generated operation and execute it
    using the current heap, including arbitrary retirement order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

def ends (r t : Mutex.Table) (i : Nat) : List Sweep.Change :=
  match r.tasks.read i,t.tasks.read i with
  | some (.live 14 _),some (.done 14 _) => relinquish i
  | _,_ => []

theorem kept (eq : awake (r.tasks.read i) = awake (t.tasks.read i)) :
    ends r t i = [] := by
  unfold ends
  split
  · rename_i _ _ first last
    rw [first,last] at eq
    contradiction
  rfl

theorem noReturns {n : Nat} (eq : ∀ j < n, awake (r.tasks.read j) = awake (t.tasks.read j)) :
    (List.range n).flatMap (ends r t) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro j mem
  exact kept (eq _ (List.mem_range.mp mem))

theorem one {n : Nat} (eq : ∀ j, j ≠ i → r.tasks.read j = t.tasks.read j)
    (last : ends r t i = relinquish i) (lt : i < n) :
    (List.range n).flatMap (ends r t) = relinquish i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    by_cases right : n = i
    · subst n
      rw [noReturns (fun j low => by rw [eq j (by omega)]),last]
      rfl
    rw [ih (by omega),kept (by rw [eq n right]),List.append_nil]

theorem calculated (a : Frames r) (b : Frames t) :
    policy.changes r t =
      (if t.tasks.next == r.tasks.next+1 then aliases r.tasks.next else []) ++
        (List.range r.tasks.next).flatMap (ends r t) := by
  change changes r t = _
  unfold changes
  have old : Denial.rules.changes r t = [] := by
    simp [Denial.rules,a.cursor,b.cursor]
  rw [old,a.clear]
  rfl

theorem transition (a : Frames r) (b : Frames t) (go : Tasks.Step m (.running r) (.running t))
    (room : t.tasks.next ≤ extra+2) :
    Sweep.applyAll o (ledger extra (workers r)) (policy.changes r t) =
      some (ledger extra (workers t)) := by
  rw [calculated a b]
  cases movement a go with
  | idle size quiet =>
    rw [noReturns quiet,same size.symm quiet]
    simp [size,Sweep.applyAll]
  | start size born quiet =>
    rw [noReturns quiet,push a size born quiet,if_pos (beq_iff_eq.mpr size),List.append_nil]
    exact acquire (listed a) a.rows.cursor (fun h => Nat.lt_irrefl _ (active.mp h).1) (by omega)
  | finish i v size member done before =>
    obtain ⟨w,was⟩ := waitingAt a member
    have deleted : ends r t i = relinquish i := by simp [ends,was,done]
    have gone : awake (t.tasks.read i) = false := by rw [done];rfl
    rw [one before deleted (active.mp member).1,pop size.symm gone
      (fun j ne => by rw [before j ne]),if_neg (by simp [size]),List.nil_append]
    exact release (listed a) member

#print axioms kept
#print axioms noReturns
#print axioms one
#print axioms calculated
#print axioms transition
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
