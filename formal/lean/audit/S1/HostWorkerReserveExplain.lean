import HostWorkerReserveSlot

/-! A successful audit supplies a reason for every fault selection.
    A parent failure or a failed mutex payment cannot be relabeled
    as a worker deadline. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open Listener
open Tasks.Selection.Terminal
variable {base : Mutex.Machine} {r t v : Table} {i tag : Nat}

theorem explained {why : Raw.Full.Fault} (origin : Signal.Origins p b base)
    (live : r.tasks.read i = some (.live tag w)) (hit : charge p b base r i = some k)
    (failure : Tasks.Fire base r i tag (base.dispatch w) (.fault why)) :
    why = .invalid ∧ Cut p b base r i k := by
  simp only [charge,live] at hit
  split at hit
  · rename_i bad
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq] at hit
    obtain ⟨_,⟨⟨⟨above,rfl⟩,worker⟩,cells⟩,hit⟩ := hit
    have same : base.dispatch w = .fault .invalid := by
      unfold refused at bad
      split at bad <;> first | contradiction | assumption
    rw [same] at failure
    cases failure
    exact ⟨rfl,w,above,live,worker,cells,same,classified hit⟩
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at hit
  obtain ⟨xs,found,_,⟨_,clean⟩,_⟩ := hit
  have inside := (Search.exactAt (Segments.precise origin) rfl found).mpr failure
  exact False.elim (Bool.false_ne_true (List.all_eq_true.mp clean _ inside))

def largest : List (Option Nat) → Option Nat
  | [] => some 0
  | x::rest => do
    let n ← x
    let m ← largest rest
    return max n m

theorem bounded {xs : List (Option Nat)} (ok : largest xs = some k) :
    (∀ x ∈ xs, ∃ n, x = some n ∧ n ≤ k) ∧ (k = 0 ∨ some k ∈ xs) := by
  induction xs generalizing k with
  | nil => cases ok;simp
  | cons x xs ih =>
    simp only [largest,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨n,rfl,m,rest,rfl⟩ := ok
    obtain ⟨limit,seen⟩ := ih rest
    constructor
    · rw [List.forall_mem_cons]
      refine ⟨⟨n,rfl,Nat.le_max_left _ _⟩,?_⟩
      intro y mem
      obtain ⟨j,rfl,le⟩ := limit y mem
      exact ⟨j,rfl,Nat.le_trans le (Nat.le_max_right _ _)⟩
    by_cases le : m ≤ n
    · exact .inr (by rw [Nat.max_eq_left le];exact .head _)
    rw [Nat.max_eq_right (by omega : n ≤ m)]
    rcases seen with rfl|mem
    · exact .inl rfl
    exact .inr (.tail _ mem)

#print axioms explained
#print axioms bounded
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
