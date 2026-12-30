import HostPayloadSwept
import HostPayloadVacant

/-! An edge annotation can request only real shared-heap operations.
    No annotation supplies its own resulting heap. The mapping from a
    scheduler edge to a sequence of operations is an input to the rule. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {s t u : State} {order : List Nat} {i : Nat}

inductive Change where
  | allocate (dst : Nat) (operand : Schema.Operand)
  | bind (src dst : Nat)
  | clone (src dst : Nat)
  | move (src dst : Nat)
  | drop (src : Nat)

def adjust (o : Heap.Oracle) (a : State) : Change → Option State
  | .allocate dst x => allocate o a dst x
  | .bind src dst => expose a src dst
  | .clone src dst => alias o a src dst
  | .move src dst => move a src dst
  | .drop src => drop a src

def applyAll (o : Heap.Oracle) : State → List Change → Option State
  | a,[] => some a
  | a,c::cs => (adjust o a c).bind fun r => applyAll o r cs

variable {c : Change} {cs : List Change} {o : Heap.Oracle}

theorem step (good : Good s) (ok : adjust o s c = some t) : Kept s t := by
  cases c with
  | allocate => exact (keptAlloc good ok).1
  | bind => exact keptOpen good ok
  | clone => exact keptAlias (oracle := o) good ok
  | move => exact keptMove good ok
  | drop => exact keptDrop good ok

theorem kept (good : Good s) (ok : applyAll o s cs = some t) : Kept s t := by
  induction cs generalizing s with
  | nil => cases ok; exact ⟨good,.refl _⟩
  | cons c cs ih =>
    rw [applyAll] at ok
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    have h := step good one
    exact h.trans (ih h.1 rest)

structure Policy (Q V : Type) where
  view : View Q V
  read : Tasks.Cell V → List Nat
  changes : Tasks.Pool Q V → Tasks.Pool Q V → List Change
  release : Nat → Tasks.Cell V → Bool

variable {Q V : Type} {a : Tasks.Pool Q V} {policy : Policy Q V}

def ready (policy : Policy Q V) (a : Tasks.Pool Q V) : Bool :=
  (List.range a.tasks.next).all (fun j => j == Tasks.mainId || (a.tasks.read j).isNone) &&
  (List.range a.cells.next).all (fun j =>
    match a.cells.read j with
    | none => true
    | some c => policy.release j c)

def Allowed (policy : Policy Q V) (a : Tasks.Pool Q V) :=
  (∀ i, i ≠ Tasks.mainId → a.tasks.read i = none) ∧
    ∀ j c, a.cells.read j = some c → policy.release j c = true

open Tasks.Selection.Terminal.Search

theorem allowed [DecidableEq V] {F : Type} {m : Tasks.Machine Q V F} {q : Q} {root : Nat}
    (prior : Tasks.Reachable m (Tasks.initial root q) (.running a)) :
    ready policy a = true ↔ Allowed policy a := by
  simp only [ready,Allowed,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq,Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨jobs,cells⟩
    constructor
    · intro j other
      cases f : a.tasks.read j with
      | none => rfl
      | some task =>
        have h := (jobs j ((bounded prior).2 _ _ f).1.2).resolve_left other
        rw [f] at h
        contradiction
    · intro j c hit
      have valid : a.cells.Valid (fun _ _ => True) := Payload.Inventory.visible prior
      have h := cells j (valid.2 _ _ hit).1.2
      rw [hit] at h
      exact h
  · rintro ⟨jobs,cells⟩
    refine ⟨fun j _ => if h : j = Tasks.mainId then .inl h else .inr (jobs j h),?_⟩
    intro j _
    cases hit : a.cells.read j with
    | none => rfl
    | some c => exact cells j c hit

#print axioms step
#print axioms kept
#print axioms allowed
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
