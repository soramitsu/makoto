import HostMixedShutdownWorkerLatest

/-! The latest lock path has an intrinsic finite bound. Every accepted
    suspension charges a step and the longest callback charges 23 more.
    No successful computation needs a guessed search depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {c t : Config}
    {f : Func} {m u : Mem} {n i d k : Nat} {w : Start}

variable {a : Continuous.Counter} {l : Nat} {r : Continuous.Lock}

theorem charge (hit : Continuous.inspect p b n w = some r) :
    w.ctrl.ticks + 24 ≤ (Continuous.back r 23).ctrl.ticks ∧
    (Continuous.back r 23).ctrl.ticks ≤ b.steps := by
  simp only [Continuous.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Calls.guarded,Option.pure_def,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨f,slot,_,⟨here,decl⟩,c,m,ran,go⟩ := hit
  split at go <;> try contradiction
  rename_i cur tail top
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.some.injEq,decide_eq_true_eq] at go
  obtain ⟨stmt,next,found,_,⟨⟨atSite,time⟩,depth⟩,req,capture,rfl⟩ := go
  have elapsed := (travel (Nat.le_refl _) ran).2
  change w.ctrl.ticks + 24 ≤ c.ticks + 1 + 23 ∧ c.ticks + 1 + 23 ≤ b.steps
  omega

def allowance (b : Raw.Budget) (w : Start) := (b.steps - w.ctrl.ticks) / 24

theorem exactDepth (hit : longest p b n w = some (a,l)) :
    l ≤ n ∧ l ≤ allowance b w ∧
    ∀ k, l ≤ k → longest p b k w = some (a,l) := by
  induction n using Nat.strongRecOn generalizing w l with
  | ind n ih =>
    rw [longest] at hit
    cases site : locate p b w with
    | none => simp [site] at hit
    | some plan =>
      cases plan with
      | retire => simp [site] at hit
      | add i =>
        cases add : Continuous.counter p b i w with
        | none => simp [site,add] at hit
        | some row =>
          simp [site,add] at hit
          obtain ⟨rfl,rfl⟩ := hit
          refine ⟨Nat.zero_le _,Nat.zero_le _,fun k _ => ?_⟩
          rw [longest]
          simp [site,add]
      | lock i =>
        cases n with
        | zero => simp [site] at hit
        | succ n =>
          simp only [site,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
            Calls.guarded,pure,Option.some.injEq,Prod.exists,Prod.mk.injEq] at hit
          obtain ⟨r,found,_,one,final,locks,next,rfl,rfl⟩ := hit
          obtain ⟨small,depth,again⟩ := ih n (Nat.lt_succ_self n) next
          obtain ⟨low,high⟩ := charge found
          refine ⟨Nat.succ_le_succ small,?_,?_⟩
          · unfold allowance at depth ⊢
            omega
          intro k room
          cases k with
          | zero => omega
          | succ k =>
            rw [longest]
            simp [site,found,one,guard,again k (by omega)]

theorem enough (hit : longest p b n w = some (a,l)) :
    longest p b (allowance b w) w = some (a,l) :=
  (exactDepth hit).2.2 _ (exactDepth hit).2.1

#print axioms charge
#print axioms exactDepth
#print axioms enough
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Early
