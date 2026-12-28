import TaskTermination
import TaskExtract

/-! The parent can spawn once. Reserve two additional steps while
    the slot is idle for the worker's return and final continuation.
    The worker itself is a literal return and issues no spawn. -/
namespace Makoto.S1.TaskProgram
open Stacks Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000

def size : Code Slot Nat → Nat
  | .seq a b => size a + size b + 2
  | .branch _ a b => max (size a) (size b) + 1
  | _ => 1

def debt : Kont Slot Nat → Nat
  | .rest c k => size c + debt k + 1
  | _ => 1

def reserve : Slot → Nat
  | .idle => 2
  | _ => 0

def popping (s : Slot) : Kont Slot Nat → Nat
  | .root => 0
  | _ => reserve s

def running (s : Slot) (k : Kont Slot Nat) : Code Slot Nat → Nat
  | .ret _ => popping s k
  | _ => reserve s

def allowance : Frame → Nat
  | .go s c k => size c + debt k + running s k c
  | .pop s _ k => debt k + popping s k

theorem popLe (s : Slot) (k : Kont Slot Nat) : popping s k ≤ reserve s := by
  cases k <;> simp [popping]

theorem runLe (s : Slot) (k : Kont Slot Nat) (c : Code Slot Nat) :
    running s k c ≤ reserve s := by
  cases c <;> first | exact Nat.le_refl _ | exact popLe _ _

theorem costs (p : Plan) (q : Frame) (ok : control p q) :
    0 < allowance q ∧ Tasks.Bound.spends (model p) allowance q ((model p).dispatch q) := by
  constructor
  · have pos (k : Kont Slot Nat) : 0 < debt k := by cases k <;> simp [debt]
    cases q with
    | go _ _ k | pop _ _ k => have := pos k; rw [allowance]; omega
  change Tasks.Bound.spends _ _ _ (dispatch (program p) (driver p) q)
  cases q with
  | pop s x k =>
    cases k with
    | root => cases x <;> trivial
    | rest tail k =>
      have h := popLe s k
      simp only [popping] at h
      have := runLe s k tail
      cases x <;> simp only [dispatch,Tasks.Bound.spends,allowance,debt,popping] <;> omega
    | _ => contradiction
  | go s c k =>
    obtain ⟨head,_⟩ := ok
    cases head with
    | ret => simp only [dispatch,Tasks.Bound.spends,allowance,size,running]; omega
    | @seq a b _ _ =>
      have h := runLe s (.rest b k) a
      simp only [running] at h
      simp only [dispatch,Tasks.Bound.spends,allowance,size,debt,running]
      omega
    | @branch _ a b _ _ =>
      have h := runLe s k a
      have h' := runLe s k b
      simp only [running] at h h'
      rw [dispatch]
      split <;> simp only [Tasks.Bound.spends,allowance,size,running] <;> omega
    | act =>
      rw [dispatch]
      simp only [driver]
      cases s with
      | idle =>
        have low (id : Option Nat) : popping (.attempt id) k = 0 := by cases k <;> rfl
        change allowance (.pop (.attempt none) .next k) < _ ∧
          ∀ i, allowance (.pop (.attempt (some i)) .next k) +
            allowance (.go .idle (.ret (fun _ => p.value)) .root) < allowance (.go .idle (.act (effect p)) k)
        simp only [allowance,size,running,low,debt,show popping .idle .root = 0 by rfl,reserve]
        constructor
        · omega
        · intro; omega
      | result n =>
        change debt k + popping (.result n) k < 1 + debt k + 0
        have h := popLe (.result n) k
        simp only [reserve] at h
        omega
      | attempt j =>
        cases j with
        | none =>
          change debt k + popping (.attempt none) k < 1 + debt k + 0
          have h := popLe (.attempt none) k
          simp only [reserve] at h
          omega
        | some j =>
          intro n
          change debt k + popping (.result n) k < 1 + debt k + 0
          have h := popLe (.result n) k
          simp only [reserve] at h
          omega


theorem bounded (p : Plan) :
    Tasks.Bound.finishes (model p) (fun v => v = p.fallback ∨ v = p.value) 11 (boot p) := by
  let post := fun v => v = p.fallback ∨ v = p.value
  let base := spec (program p) (driver p) post
  let S := guarded base (control p)
  let root := start (program p) 0 .idle
  have rank : Tasks.Bound.ranked (model p) S allowance :=
    fun _ q h => costs p q h.2
  have rules : Tasks.AllGoals (model p) S :=
    (discipline p).goals (scheduler_goals post (goals p) (compatible p))
  have policy : Policy rights (model p) S := (discipline p).policy
  have answers : Responsive (model p) S :=
    fun t q h => responsive (target := post) (compatible p) t q h.1
  have init : S.frame 0 root := by
    refine ⟨?_,entry p⟩
    exact start_ready (target := post) ((Forward.exact _).mp (goals p))
      (show ((program p).lookup 0).pre .idle from rfl) (fun _ _ h => h)
  have cap : allowance root = 11 := rfl
  rw [← cap]
  exact Tasks.Bound.terminates (q := root) (root := 0) (R := rights) rank
    (fun out path => ⟨Tasks.sound rules init out path,
      soundness rules policy answers init (fun _ h => h) path⟩)

def Finishes (q : Schema.Program) (post : Nat → Prop) (steps : Nat) :=
  (∃ plan, extract q = some plan) ∧
    ∀ plan, extract q = some plan → Tasks.Bound.finishes (model plan) post steps (boot plan)

theorem checked_termination {q : Schema.Program} {p : Plan} (ok : extract q = some p) :
    Finishes q (fun v => v = p.fallback ∨ v = p.value) 11 := by
  refine ⟨⟨p,ok⟩,?_⟩
  intro plan read
  rw [ok] at read
  cases read
  exact bounded p

#print axioms bounded
#print axioms checked_termination
end Makoto.S1.TaskProgram
