import HostTaskCall

/-! A fork with independent decoded calls in the parent and worker.
    The parent keeps the worker ticket across its call, then joins.
    A refused spawn gives no ticket and still runs the parent call. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Pair
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {obs : Obs} {left right : Input} {x y : Answer}
  {parent child : Answer → Prop}

inductive Pc where
  | fork
  | parent (worker : Option Nat)
  | child
  | waiting (worker : Nat) (first : Answer)
  | done (first : Answer) (second : Option Answer)
  | result (second : Answer)
  | bad

inductive Payload (obs : Obs) where
  | offer (bit : Bool) (reply : Machine.Choice obs)
  | result (second : Answer)
  | done (first : Answer) (second : Option Answer)

def sample : Payload obs → Bool × Machine.Choice obs
  | .offer bit reply => (bit,reply)
  | _ => (false,fallback obs)

def driver (left right : Input) (obs : Obs) : Driver Pc (Payload obs) obs where
  issue
    | .fork => .schedule (.spawn 1 .child .parent)
    | .parent _ => .call left
    | .child => .call right
    | .waiting i x => .schedule (.join i 1 fun v => match v with
        | .result y => .done x (some y)
        | _ => .bad)
    | .result y => .schedule (.ret (.result y))
    | .done x y => .schedule (.ret (.done x y))
    | .bad => .schedule (.fault .invalid)
  resume
    | .child,y => .result y
    | .parent none,x => .done x none
    | .parent (some i),x => .waiting i x
    | _,_ => .bad
  wrap _ x _ := x
  sample := sample
  covers := by rintro ⟨bit,reply⟩; exact ⟨.offer bit reply,rfl⟩

def owns : RightsOf Pc
  | .parent (some i) | .waiting i _ => fun x => x = .worker i 1
  | _ => fun _ => False

def invariant (parent child : Answer → Prop) (obs : Obs) : Spec Pc (Payload obs) where
  frame t
    | .fork | .parent _ => t = 0
    | .child => t = 1
    | .waiting _ x => t = 0 ∧ parent x
    | .done x y => t = 0 ∧ parent x ∧ ∀ v, y = some v → child v
    | .result y => t = 1 ∧ child y
    | .bad => False
  result t
    | .result y => t = 1 ∧ child y
    | .done x y => t = 0 ∧ parent x ∧ ∀ v, y = some v → child v
    | .offer .. => False
  cell _ _ := False
  permits := owns

def certified (p : Schema.Program) (obs : Obs) (a : Input) (test : Answer → Prop) :=
  ∃ limit, (limit = true → test .limit) ∧
    conditions p a obs limit (Bound.visiblePost (fun _ _ c s v => test (.returned c s v)))

theorem parentReady (h : certified p obs left parent) (id : Option Nat) :
    ready p (driver left right obs) (invariant parent child obs) 0 (.parent id) left := by
  have valid (x : Answer) (ok : parent x) :
      allowed (driver left right obs) (invariant parent child obs) 0 (.parent id) x := by
    cases id with
    | none => exact ⟨⟨rfl,ok,by simp⟩,fun _ h => h⟩
    | some => exact ⟨⟨rfl,ok⟩,fun _ h => h⟩
  obtain ⟨limit,stop,run⟩ := h
  refine ⟨limit,fun eq => valid _ (stop eq),functionIff.mpr ?_⟩
  exact Package.weaken (fun _ _ _ _ h => valid _ h) (functionIff.mp run)

theorem childReady (h : certified p obs right child) :
    ready p (driver left right obs) (invariant parent child obs) 1 .child right := by
  have valid (x : Answer) (ok : child x) :
      allowed (driver left right obs) (invariant parent child obs) 1 .child x :=
    ⟨⟨rfl,ok⟩,fun _ h => h⟩
  obtain ⟨limit,stop,run⟩ := h
  refine ⟨limit,fun eq => valid _ (stop eq),functionIff.mpr ?_⟩
  exact Package.weaken (fun _ _ _ _ h => valid _ h) (functionIff.mp run)

variable [DecidableEq (Payload obs)]

theorem obligations (l : certified p obs left parent) (r : certified p obs right child) :
    rules p (driver left right obs) (invariant parent child obs) := by
  intro tag pc h
  cases pc with
  | fork =>
    change tag = 0 at h
    subst tag
    exact ⟨⟨rfl,rfl,fun _ => rfl⟩,
      ⟨fun _ h => h,fun _ h => h,fun _ _ =>
        ⟨fun _ h => Or.inr h,fun _ _ _ h => False.elim h⟩⟩,trivial⟩
  | parent id =>
    change tag = 0 at h
    subst tag
    exact parentReady l id
  | child =>
    change tag = 1 at h
    subst tag
    exact childReady r
  | waiting i x =>
    change tag = 0 ∧ parent x at h
    refine ⟨?_,⟨rfl,?_⟩,trivial⟩
    · intro v good
      cases v with
      | result y =>
        exact ⟨h.1,h.2,fun _ eq => by cases eq; exact good.2⟩
      | offer => contradiction
      | done => exact False.elim (by have : 1 = 0 := good.1; contradiction)
    · intro v ticket
      cases v <;> exact fun h => False.elim h
  | done | result => exact ⟨h,trivial,trivial⟩
  | bad => contradiction

theorem sound (l : certified p obs left parent) (r : certified p obs right child) :
    Correct p (driver left right obs) (invariant parent child obs) 0 .fork :=
  Scheduled.sound (obligations l r) rfl (fun _ h => h)

#print axioms sound
end Makoto.S1.HostReserve.VC.Scheduled.Pair
