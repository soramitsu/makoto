import HostBorrowFlow

/-! Grant a budget for one call at each remaining statement. A leaf
    returning early can give back its unused steps. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {b : Raw.Budget} {i n N H h : Nat} {allow : Policy}
  {c : Raw.Config Window} {f : Func} {args : List Full.Value}
  {input : Calls.Oracle} {m : Calls.State} {w : Effects.World}

theorem later (advice : Raw.Advice) :
    c.ticks ≤ (Raw.step machine p b advice c).state.ticks := by
  rw [Raw.step]
  cases c.live.stack with
  | nil => exact Nat.le_refl _
  | cons task rest =>
    cases task with
    | block x =>
      rw [Raw.dispatch]
      cases machine.fetch x with
      | none => exact Nat.le_refl _
      | some a =>
        obtain ⟨stmt,next⟩ := a
        rw [Raw.fetch]
        split
        · exact Nat.le_refl _
        · dsimp only
          split
          · exact Nat.le_succ _
          · rw [(Raw.actionCost ..).2]
            exact Nat.le_succ _
    | loop l ph =>
      cases ph <;> simp only [Raw.dispatch,Raw.phaseStep] <;>
        (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

def room (N H n h : Nat) := h + (h - n) * N ≤ H

theorem remains {k : Nat} (has : room N H n h) (time : n ≤ k) : room N H k h :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left time _)) _) has

theorem reserve {tail : Nat} (has : room N H n h) (rest : n + (tail + 1) ≤ h) :
    n + 1 + N ≤ H ∧ ∀ k, k ≤ n+1+N → room N H k (k+tail) := by
  have mul := Nat.mul_le_mul_right N (show tail+1 ≤ h-n by omega)
  rw [Nat.add_mul, Nat.one_mul] at mul
  unfold room at *
  constructor
  · omega
  · intro k limit
    rw [Nat.add_sub_cancel_left]
    omega

def timed [Meaning] (p : Schema.Program) (allow : Policy) (f : Func) (i : Nat)
    (args : List Full.Value) (b : Raw.Budget) (input : Calls.Oracle) (N H : Nat) :
    Continue Window :=
  fun c m w => ∃ h, phase p allow f i args b input 0 h c m w ∧ room N H c.ticks h

variable [Meaning]

theorem hasTime (here : timed p allow f i args b input N H c m w) : c.ticks < H := by
  obtain ⟨h,⟨x,t,s,stack,rfl,_,len,_,_,pending⟩,has⟩ := here
  have small : (pos i x t stack).ticks < h := smaller pending len
  exact Nat.lt_of_lt_of_le small (Nat.le_trans (Nat.le_add_right _ _) has)

theorem timedStep {obs : Machine.Obs} {run : X (Machine.Change obs)} {I : Continue Window}
    (lift : ∀ after s u, timed p allow f i args b input N H after s u → I after s u)
    (has : room N H c.ticks h)
    (proof : localGoal p b (source args 0 h p f)
      (phase p allow f i args b input 0 h) c run) :
    localGoal p b (promises args p f) I c run := by
  cases run with
  | error => exact proof
  | ok d =>
    simp only [localGoal] at proof ⊢
    cases eq : d.result <;> rw [eq] at proof
    · exact lift _ _ _ ⟨h,proof,remains has (later _)⟩
    · exact proof.2.2

def allowance (N : Nat) (code : Block) := ticks max code + ticks max code * N

theorem restart {x : Window} {spine : Raw.Spine Window} {k : Nat} {s : Store}
    (test : chain p allow (machine.rest x) = true)
    (stack : checkedStack p allow spine)
    (left : Wrapper.Pending p f args (machine.rest x) s (Resumes p f args spine))
    (budget : room N H k (k + paths max (machine.rest x) (pendingTicks max spine))) :
    timed p allow f i args b input N H (pos i x k spine) (Calls.boot f i s b input) w :=
  ⟨_,⟨x,k,s,spine,rfl,rfl,⟨Nat.zero_le _,Nat.le_refl _⟩,test,stack,left⟩,budget⟩

#print axioms reserve
#print axioms timedStep

end Makoto.S1.HostLive.StaticFlow.Sequence
