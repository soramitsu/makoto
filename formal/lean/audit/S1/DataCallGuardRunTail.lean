import DataCallGuardRunTurn

/-! The common return consumes one paid step after an uncharged pop.
    Only the true arm spends the additional step on MemSwap. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
open Schema Goal
open Generic (array octet byteOk inputSize)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

variable {xs : List UInt8} {i j : Nat} {b : Budget} {n ticks : Nat}

def answer (xs : List UInt8) (ticks : Nat) : Report := .done ticks unit (some (array xs))

def endOf (b : Budget) (n ticks : Nat) (xs : List UInt8) : Report :=
  pop n ticks (pay b (n-1) 6 ticks (answer xs (ticks+1)))

theorem returnedPc (room : ticks < b.steps) :
    step machine P b {} (exitAt ticks) =
      ⟨.ret,.returned,⟨⟨1,[.block ⟨root,5⟩],false,false⟩,[],ticks+1⟩⟩ := by
  have openNext : ¬ b.steps < ticks+1 := by omega
  simp [step,exitAt,dispatch,machine,Raw.advance,root,body,fetch,locking,plan,act,openNext]

theorem atExit (h : Small xs i j) (flag : Bool) :
    seenAt b n (exitAt ticks) (state xs i j (bit flag)) =
      pay b n 6 ticks (answer xs (ticks+1)) := by
  have atPC : Paid (exitAt ticks) 6 ticks := ⟨rfl,rfl,fun _ => rfl⟩
  cases n with
  | zero => rfl
  | succ n =>
    by_cases full : b.steps ≤ ticks
    · simp only [seenAt,drive,pay,Nat.succ_ne_zero,if_false,atPC.spentAt,full,
        decide_true,if_true,report,atPC.number,atPC.clock]
      rfl
    · simp only [seenAt,drive,pay,Nat.succ_ne_zero,if_false,atPC.spentAt,full,decide_false,
        Bool.false_eq_true,last,shaped _ _ (shapedTest h flag),if_true,
        returnedPc (Nat.lt_of_not_le full),canFinish h flag,report]
      rfl

def pc (flag : Bool) := if flag then 1 else 0

theorem afterArm (h : Small xs i j) (flag : Bool) :
    seenAt b n (arm flag (pc flag)) (state xs i j (bit flag)) =
      endOf b n (4 + pc flag) xs := by
  have free : spent machine b (arm flag (pc flag)) = false := by cases flag <;> rfl
  have next : step machine P b {} (arm flag (pc flag)) =
      ⟨.pop,.running,exitAt (4 + pc flag)⟩ := by cases flag <;> rfl
  have effect : effectAt machine engine P F (mem b (state xs i j (bit flag)))
      (arm flag (pc flag)).live.stack = .ok {data := mem b (state xs i j (bit flag))} := by
    cases flag <;> rfl
  cases n with
  | zero => cases flag <;> rfl
  | succ n =>
    simp only [seenAt,drive,free,Bool.false_eq_true,if_false,effect,
      shaped _ _ (shapedTest h flag),if_true,next,before,endOf,pop,Nat.succ_ne_zero]
    exact atExit h flag

theorem onTrue (h : Generic.Input xs i j) :
    seenAt b n (arm true 0) (state xs i j (bit true)) =
      pay b n 4 4 (endOf b (n-1) 5 (Generic.swapped h)) := by
  have post : Small (Generic.swapped h) i j := by
    have moved := Generic.swappedInput h
    exact ⟨moved.bound,moved.leftSize,moved.rightSize⟩
  exact turn ⟨rfl,rfl,fun _ => rfl⟩ (exchange h b) (shapedTest post true)
    swapPc (afterArm post true)

def armResult (b : Budget) (n : Nat) (h : Small xs i j)
    (left : i < xs.length) (right : j < xs.length) : Report :=
  if ne : i ≠ j then pay b n 4 4 (endOf b (n-1) 5
    (Generic.swapped (xs := xs) (i := i) (j := j) ⟨h.len,left,right,ne⟩))
  else endOf b n 4 xs

theorem comparedAt (h : Small xs i j) (left : i < xs.length) (right : j < xs.length) :
    seenAt b n (cfg 3) (tested xs i j) = pay b n 3 3 (armResult b (n-1) h left right) := by
  let flag := decide (i ≠ j)
  refine turn ⟨rfl,rfl,fun _ => rfl⟩ (pick _ _ _ flag b) (shapedTest h flag)
    (branchPc flag) ?_
  unfold flag armResult
  by_cases ne : i ≠ j
  · rw [dif_pos ne,decide_eq_true ne]
    exact onTrue ⟨h.len,left,right,ne⟩
  · rw [dif_neg ne,decide_eq_false ne]
    exact afterArm h false

#print axioms atExit
#print axioms afterArm
#print axioms onTrue
#print axioms comparedAt
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
