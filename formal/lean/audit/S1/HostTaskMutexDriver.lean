import HostTaskMutex

/-! Share a single read/write mutex across a parent and a worker.
    The caller supplies two arbitrary lists of lock callbacks, a cell
    invariant, and the split of its external references. Spawn refusal
    retains both portions. A completed worker transfers its portion
    back on join. Only the parent can consume the worker handle. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Mutex
open Raw.Full.SharedHeap Raw.Full.SharedHeap.Schedule HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {A : Type} {obs : Obs} {p : Schema.Program} {x : A} {I : A → Prop}
  {left right : List (Callback A)} {tag : Nat} {op : Callback A}

inductive Pc (A : Type) where
  | start
  | fork (j : Nat)
  | parent (j : Nat) (worker : Option Nat) (todo : List (Callback A))
  | child (j : Nat) (todo : List (Callback A))
  | done
  | bad

def sample : Payload A obs → Bool × Machine.Choice obs
  | .offer bit reply => (bit,reply)
  | _ => (false,fallback obs)

def driver (x : A) (left right : List (Callback A)) (obs : Obs) :
    Driver (Pc A) (Payload A obs) obs where
  issue
    | .start => .schedule (.newCell ⟨.mutex,2,.value x⟩ .fork)
    | .fork j => .schedule (.spawn 1 (.child j right) (fun h => .parent j h left))
    | .parent j h (op::more) => .schedule (.withLock j 2 (lock op (.parent j h more)))
    | .child j (op::more) => .schedule (.withLock j 2 (lock op (.child j more)))
    | .parent _ none [] | .done => .schedule (.ret .completed)
    | .parent _ (some h) [] => .schedule (.join h 1 (fun _ => .done))
    | .child _ [] => .schedule (.ret .worker)
    | .bad => .schedule (.fault .invalid)
  resume _ _ := .bad
  wrap _ v _ := v
  sample := sample
  covers := by rintro ⟨bit,reply⟩; exact ⟨.offer bit reply,rfl⟩

def owns : RightsOf (Pc A)
  | .fork j | .parent j none _ | .child j _ => fun t => t = .cell j .mutex 2 false
  | .parent j (some h) _ => fun t => t = .cell j .mutex 2 false ∨ t = .worker h 1
  | _ => fun _ => False

def safe (I : A → Prop) (ops : List (Callback A)) : Prop :=
  ∀ op ∈ ops, Total I op

def invariant (I : A → Prop) (obs : Obs) : Spec (Pc A) (Payload A obs) where
  frame t
    | .start | .fork _ | .done => t = 0
    | .parent _ _ todo => t = 0 ∧ safe I todo
    | .child _ todo => t = 1 ∧ safe I todo
    | .bad => False
  result t
    | .worker => t = 1
    | .completed => t = 0
    | _ => False
  cell t v := t = 2 ∧ ∃ old, v = .value old ∧ I old
  permits := owns

theorem goals {k : Pc A} (total : Total I op) (next : (invariant I obs).frame tag k) :
    Tasks.Lock.Goals (invariant I obs).toSpec tag 2 (lock op k) := by
  constructor
  · rintro _ ⟨_,old,rfl,_⟩
    exact ⟨old,rfl⟩
  · rintro _ ⟨_,old,rfl,valid⟩ _ o
    obtain ⟨after,result,ran,_⟩ := total old valid o
    refine ⟨.value after,.value result,?_⟩
    change applyTo op _ o = _
    simp [applyTo,ran]
  · rintro _ ⟨_,old,rfl,valid⟩ _ o out body
    obtain ⟨after,result,ran,ok⟩ := total old valid o
    change applyTo op _ o = out at body
    have eq : applyTo op (.value old : Payload A obs) o = .ok (.value after,.value result) := by
      simp [applyTo,ran]
    exact ⟨.value after,.value result,body.symm.trans eq,⟨rfl,after,rfl,ok⟩,o,eq⟩
  · exact fun _ _ _ _ _ _ _ => next

variable [DecidableEq (Payload A obs)]

theorem obligations (init : I x) (l : safe I left) (r : safe I right) :
    rules p (driver x left right obs) (invariant I obs) := by
  intro tag pc h
  cases pc with
  | start =>
    exact ⟨⟨⟨rfl,x,rfl,init⟩,fun _ => h⟩,fun _ => ⟨false,fun _ k => Or.inr k⟩,trivial⟩
  | fork j =>
    refine ⟨⟨⟨rfl,r⟩,⟨h,l⟩,fun _ => ⟨h,l⟩⟩,
      ⟨fun _ k => k,fun _ k => k,?_⟩,trivial⟩
    intro id _
    refine ⟨fun _ k => k,?_⟩
    intro a b ha hb eq
    change b = .cell j .mutex 2 false at hb
    subst b
    change a = .cell j .mutex 2 false ∨ a = .worker id 1 at ha
    rcases ha with rfl|rfl
    · exact ⟨by simp [Ticket.exclusive],by simp [Ticket.exclusive]⟩
    · contradiction
  | parent j worker todo =>
    change tag = 0 ∧ safe I todo at h
    cases todo with
    | nil =>
      cases worker with
      | none => exact ⟨h.1,trivial,trivial⟩
      | some id =>
        exact ⟨fun _ _ => h.1,⟨Or.inr rfl,fun _ _ k => False.elim k⟩,trivial⟩
    | cons op more =>
      have run := goals (obs := obs) (k := .parent j worker more) (tag := tag)
        (h.2 op (by simp)) ⟨h.1,fun a ha => h.2 a (List.mem_cons_of_mem _ ha)⟩
      cases worker with
      | none => exact ⟨run,⟨⟨false,rfl⟩,fun _ _ k => k⟩,trivial⟩
      | some => exact ⟨run,⟨⟨false,Or.inl rfl⟩,fun _ _ k => k⟩,trivial⟩
  | child j todo =>
    change tag = 1 ∧ safe I todo at h
    cases todo with
    | nil => exact ⟨h.1,trivial,trivial⟩
    | cons op more =>
      have run := goals (obs := obs) (k := .child j more) (tag := tag)
        (h.2 op (by simp)) ⟨h.1,fun a ha => h.2 a (List.mem_cons_of_mem _ ha)⟩
      exact ⟨run,⟨⟨false,rfl⟩,fun _ _ k => k⟩,trivial⟩
  | done => exact ⟨h,trivial,trivial⟩
  | bad => contradiction

def price (l r : Nat) : Price (Pc A) where
  task
    | .start => l + r + 5
    | .fork _ => l + r + 4
    | .parent _ _ todo => todo.length + 2
    | .child _ todo => todo.length + 1
    | .done | .bad => 1
  resume _ := 1

theorem sufficient :
    paid (driver x left right obs) (invariant I obs) (price left.length right.length) := by
  refine ⟨fun _ _ => Nat.le_refl 1,?_⟩
  intro tag pc _
  cases pc with
  | start => exact ⟨Nat.zero_lt_succ _,fun _ => Nat.lt_succ_self _⟩
  | fork =>
    simp only [driver,price,Tasks.Bound.spends]
    constructor
    · omega
    · exact ⟨by omega,fun _ => by omega⟩
  | done | bad => exact ⟨Nat.zero_lt_succ _,trivial⟩
  | parent j w todo =>
    cases todo with
    | nil =>
      cases w
      · exact ⟨Nat.zero_lt_succ _,trivial⟩
      · exact ⟨Nat.zero_lt_succ _,fun _ => Nat.lt_succ_self 1⟩
    | cons => exact ⟨Nat.zero_lt_succ _,fun _ => Nat.lt_succ_self _⟩
  | child j todo =>
    cases todo with
    | nil => exact ⟨Nat.zero_lt_succ _,trivial⟩
    | cons => exact ⟨Nat.zero_lt_succ _,fun _ => Nat.lt_succ_self _⟩

#print axioms goals
#print axioms obligations
#print axioms sufficient
end Makoto.S1.HostReserve.VC.Scheduled.Mutex
