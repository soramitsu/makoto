import HostTaskCost
import TaskExtract

/-! A parent extracted from Core can launch a child running indexed
    Core directly. Only a successful u64 return can satisfy the join.
    The spawn failure path uses the source fallback. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {obs : Obs} {p : Schema.Program} {a : Input} {fallback : Nat} {test : Nat → Prop}

inductive Pc where
  | start
  | worker
  | wait (id : Nat)
  | done (v : Nat)
  | report (v : Nat)
  | invalid

inductive Payload (obs : Obs) where
  | offer (bit : Bool) (reply : Machine.Choice obs)
  | value (v : Nat)

def read : Raw.Full.Value → Option Nat
  | .node (.number z .U64) [] =>
    if 0 ≤ z ∧ z < 2^64 then some z.toNat else none
  | _ => none

def resume : Answer → Pc
  | .limit => .invalid
  | .returned _ _ v => match read v with
    | none => .invalid
    | some x => .report x

def driver (a : Input) (fallback : Nat) (obs : Obs) : Driver Pc (Payload obs) obs where
  issue
    | .start => .schedule (.spawn 1 .worker fun id => match id with
        | none => .done fallback
        | some j => .wait j)
    | .worker => .call a
    | .wait id => .schedule (.join id 1 fun v => match v with
        | .value n => .done n
        | _ => .invalid)
    | .done v | .report v => .schedule (.ret (.value v))
    | .invalid => .schedule (.fault .invalid)
  resume _ r := resume r
  wrap _ x _ := x
  sample
    | .offer b x => (b,x)
    | .value _ => (false,VC.fallback obs)
  covers := by rintro ⟨bit,x⟩; exact ⟨.offer bit x,rfl⟩

def owns : RightsOf Pc
  | .wait i => fun x => x = .worker i 1
  | _ => fun _ => False

def invariant (fallback : Nat) (test : Nat → Prop) (obs : Obs) (before : Bool := true) : Spec Pc (Payload obs) where
  frame t
    | .start => t = 0 ∧ before = true
    | .wait _ => t = 0
    | .worker => t = 1
    | .report n => t = 1 ∧ test n
    | .done n => t = 0 ∧ (before = true ∧ n = fallback ∨ test n)
    | .invalid => False
  result t
    | .value n => if t = 1 then test n else before = true ∧ n = fallback ∨ test n
    | .offer .. => False
  cell _ _ := False
  permits := owns

def price (a : Input) : Price Pc where
  task
    | .start => a.fuel + 7
    | .worker => a.fuel + 4
    | .wait _ => 2
    | _ => 1
  resume _ := 1

def successful (test : Nat → Prop) : Contract :=
  fun _ _ _ _ v => ∃ n, read v = some n ∧ test n

def valid (p : Schema.Program) (a : Input) (obs : Obs) (test : Nat → Prop) :=
  conditions p a obs false (successful test)

variable {before : Bool}

theorem prepared (run : valid p a obs test) :
    ready p (driver a fallback obs) (invariant fallback test obs before) 1 .worker a := by
  refine ⟨false,by simp,functionIff.mpr ?_⟩
  apply Package.weaken _ (functionIff.mp run)
  rintro _ _ _ v ⟨n,val,ok⟩
  have eq (c : Control) (s : State) :
      (driver a fallback obs).resume .worker (.returned c s v) = .report n := by
    simp [driver,resume,val]
  unfold Bound.visiblePost post allowed
  rw [eq]
  exact ⟨⟨rfl,ok⟩,fun _ h => h⟩

variable [DecidableEq (Payload obs)]

theorem obligations (run : valid p a obs test) :
    rules p (driver a fallback obs) (invariant fallback test obs before) := by
  intro t pc h
  cases pc with
  | start =>
    change t = 0 ∧ before = true at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨⟨rfl,⟨rfl,.inl ⟨rfl,rfl⟩⟩,fun _ => rfl⟩,
      ⟨fun _ h => h,fun _ h => h,fun _ _ =>
        ⟨fun _ h => Or.inr h,fun _ _ _ h => False.elim h⟩⟩,trivial⟩
  | worker =>
    change t = 1 at h
    subst t
    exact prepared run
  | wait =>
    refine ⟨?_,⟨rfl,?_⟩,trivial⟩
    · intro v ok
      cases v with
      | value => exact ⟨h,.inr ok⟩
      | offer => contradiction
    · intro v ticket
      cases v <;> exact fun h => False.elim h
  | done n =>
    change t = 0 ∧ _ at h
    obtain ⟨rfl,ok⟩ := h
    exact ⟨ok,trivial,trivial⟩
  | report n =>
    change t = 1 ∧ _ at h
    obtain ⟨rfl,ok⟩ := h
    exact ⟨ok,trivial,trivial⟩
  | invalid => contradiction

theorem sufficient :
    paid (driver a fallback obs) (invariant fallback test obs) (price a) := by
  constructor
  · intro pc r
    change (price a).task (resume r) ≤ 1
    cases r <;> simp only [resume] <;> (repeat' split) <;> exact Nat.le_refl _
  · intro t pc _
    cases pc with
    | start =>
      refine ⟨Nat.zero_lt_succ _,?_,fun _ => ?_⟩
      all_goals simp only [price]; omega
    | worker => exact ⟨Nat.zero_lt_succ _,by simp [price,driver];omega⟩
    | wait =>
      refine ⟨Nat.zero_lt_succ _,?_⟩
      intro v
      cases v <;> exact Nat.lt_succ_self _
    | _ => exact ⟨Nat.zero_lt_succ _,trivial⟩

theorem total (run : valid p a obs test) :
    Correct p (driver a fallback obs) (invariant fallback test obs) 0 .start ∧
    Tasks.Bound.finishes (machine p (driver a fallback obs))
      ((invariant fallback test obs).result 0) (a.fuel+7) (Tasks.initial 0 (.task .start)) :=
  ⟨sound (q := Pc.start) (tag := 0) (obligations (before := true) run) ⟨rfl,rfl⟩ (fun _ h => h),
    termination (q := Pc.start) (tag := 0) (obligations (before := true) run) sufficient ⟨rfl,rfl⟩ (fun _ h => h)⟩

#print axioms total
end Makoto.S1.HostReserve.VC.Scheduled.Fork
