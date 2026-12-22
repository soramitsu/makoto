import Std

/-! Two control semantics for a projection of the execution functions.
Inputs to a step include its decision or primitive response. The state may
include all registers, working storage and an exception payload. -/
namespace NiuePay.EffectGraph

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

inductive Source where
  | done | raise | fork (yes no : Nat)
  | call (key : Nat) (throws : Bool) (next : Nat)
  deriving DecidableEq

inductive C where
  | ret (pending : Bool)
  | branch (onFalse onTrue : Nat)
  | invoke (fallthrough : Nat) (name : Nat) (inspect : Bool)
  deriving DecidableEq

inductive PC where
  | live (i : Nat)
  | stopped (pending : Bool)
  | aborted
  deriving DecidableEq

inductive Input where
  | finish | choice (yes : Bool)
  | result (name : Nat) (pending aborted : Bool)
  deriving DecidableEq

def source : Source → Input → Option PC
  | .done, .finish => some (.stopped false)
  | .raise, .finish => some (.stopped true)
  | .fork i j, .choice b => some (.live (if b then i else j))
  | .call k raises n, .result a err abort =>
    if k != a then none
    else if abort then some .aborted
    else if err then (if raises then some (.stopped true) else none)
    else some (.live n)
  | _, _ => none

def generated : C → Input → Option PC
  | .ret flag, .finish => some (.stopped flag)
  | .branch i j, .choice b => some (.live (if !b then i else j))
  | .invoke n k inspect, .result a flag abort =>
    if k == a then
      if abort then some .aborted
      else if inspect && flag then some (.stopped true)
      else some (.live n)
    else none
  | _, _ => none

/-- A pending return from an unchecked primitive must be independently
    ruled out. The C semantics itself falls through in that case. -/
def permitted : Source → Input → Prop
  | .call _ false _, .result _ true false => False
  | _, _ => True

def lower : Source → C
  | .done => .ret false
  | .raise => .ret true
  | .fork i j => .branch j i
  | .call k p n => .invoke n k p

theorem instruction (op : Source) (x : Input) (h : permitted op x) :
    generated (lower op) x = source op x := by
  cases op <;> cases x <;> try rfl
  · rename_i b
    cases b <;> rfl
  · rename_i k p n a f b
    cases p <;> cases f <;> cases b <;> simp_all [permitted,generated,source,lower]

def inside (size : Nat) : Source → Bool
  | .fork y n => y < size && n < size
  | .call _ _ i => i < size
  | _ => true

structure Pair where
  sail : List Source
  c : List C

def Valid (p : Pair) : Prop :=
  0 < p.sail.length ∧ p.sail.all (inside p.sail.length) = true ∧
  p.c = p.sail.map lower

instance (p : Pair) : Decidable (Valid p) := by unfold Valid; infer_instance

def step {α : Type} (sem : α → Input → Option PC) (body : List α) :
    PC → Input → Option PC
  | .live i, x => body[i]?.bind (sem · x)
  | _, _ => none

theorem closed (p : Pair) (ok : Valid p) (s : PC) (x : Input) (i : Nat)
    (h : step source p.sail s x = some (.live i)) : i < p.sail.length := by
  cases s <;> simp [step] at h
  rename_i j
  cases get : p.sail[j]? with
  | none => simp [get] at h
  | some op =>
    have ok' := List.all_eq_true.mp ok.2.1 op (List.mem_of_getElem? get)
    simp only [get, Option.bind_some] at h
    cases op <;> cases x <;> simp [source,inside] at h ok'
    · split at h <;> subst i <;> first | exact ok'.1 | exact ok'.2
    · rename_i k b n a f t
      cases b <;> cases f <;> cases t <;> simp_all

variable {σ : Type}
abbrev Effects (σ : Type) := Nat → σ → Input → σ → Prop

/-- Unbounded finite traces, including prefixes of nonterminating loops. -/
inductive Run (stepper : PC → Input → Option PC) (r : Effects σ) :
    PC → σ → List Input → PC → σ → Prop
  | nil {pc s} : Run stepper r pc s [] pc s
  | cons {i s x q t xs z u} :
    r i s x t → stepper (.live i) x = some q →
    Run stepper r q t xs z u → Run stepper r (.live i) s (x::xs) z u

theorem transport {a b : PC → Input → Option PC} {r : Effects σ}
    (ok : ∀ i s x t, r i s x t → a (.live i) x = b (.live i) x)
    {pc s xs z u} (h : Run a r pc s xs z u) : Run b r pc s xs z u := by
  induction h with
  | nil => exact .nil
  | cons fire next _ ih => exact .cons fire ((ok _ _ _ _ fire).symm.trans next) ih

def Safe (p : Pair) (r : Effects σ) : Prop :=
  ∀ i s x t, r i s x t → ∀ op, p.sail[i]? = some op → permitted op x

theorem traces (p : Pair) (ok : Valid p) (r : Effects σ) (safe : Safe p r)
    (pc : PC) (s : σ) (xs : List Input) (z : PC) (u : σ) :
    Run (step generated p.c) r pc s xs z u ↔ Run (step source p.sail) r pc s xs z u := by
  have one : ∀ i s x t, r i s x t →
      step generated p.c (.live i) x = step source p.sail (.live i) x := by
    intro i s x t fire
    simp only [ok.2.2,step,List.getElem?_map]
    cases eq : p.sail[i]? with
    | none => rfl
    | some op => exact instruction op x (safe _ _ _ _ fire op eq)
  exact ⟨transport one, transport fun i s x t h => (one i s x t h).symm⟩

#print axioms instruction
#print axioms closed
#print axioms transport
#print axioms traces
end NiuePay.EffectGraph
