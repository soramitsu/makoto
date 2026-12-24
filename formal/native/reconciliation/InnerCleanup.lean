import ReturnRows
import InnerInvocation

/-! The C state need not equal its projection. Dropping a temporary may
change private storage, including the stale exception slot when clear.
A live exception must retain its payload. -/
namespace NiuePay.InnerCleanup
open InnerPaths InnerHandlers InnerReturns
set_option autoImplicit false

variable {α β : Type}

structure Runtime (α β : Type) where
  state : β → Store (World α)
  flag : β → Bool
  payload : β → Fault
  drop : β → β
  externalStep : Bool → Bool → Prop
  call : String → List Scalar.Arg → β → β → Prop

def observe (c : Runtime α β) (pending : Bool) (x : β) : Response (World α) :=
  if pending then .thrown (c.state x) (c.payload x) else .ok (c.state x)

def result (c : Runtime α β) (x : β) := observe c (c.flag x) x

structure Preserves (c : Runtime α β) : Prop where
  foreign : ∀ a b, c.externalStep a b → b = a
  store : ∀ x, c.state (c.drop x) = c.state x
  pending : ∀ x, c.flag (c.drop x) = c.flag x
  live : ∀ x, c.flag x = true → c.payload (c.drop x) = c.payload x

theorem drops (c : Runtime α β) (law : Preserves c) (ops : List Op) (x : β) :
    c.flag (tail c.drop ops x) = c.flag x ∧ result c (tail c.drop ops x) = result c x := by
  induction ops generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons op ops ih =>
    cases op with
    | drop =>
      change c.flag (tail c.drop ops (c.drop x)) = _ ∧ result c (tail c.drop ops (c.drop x)) = _
      rw [(ih (c.drop x)).1, (ih (c.drop x)).2, law.pending]
      cases h : c.flag x with
      | false => simp [result,observe,law.pending,law.store,h]
      | true => simp [result,observe,law.pending,law.store,h,law.live x h]
    | _ => exact ih x

def finish (c : Runtime α β) (e : Exit) (x : β) :=
  resume c.drop e (c.flag x) x

/-- The unchecked case obtains the clear bit from the graph, including
transitive calls, without assuming the callee's exception bit is clear. -/
theorem resume_exact (c : Runtime α β) (law : Preserves c) (e : Exit)
    (mem : e ∈ summaries) (x : β)
    (run : ∀ i, e.mode = .inr i → Run closed c.externalStep i false (c.flag x)) :
    let y := finish c e x
    y.1 = c.flag y.2 ∧ y.1 = c.flag x ∧ observe c y.1 y.2 = result c x := by
  have flag := congrArg Prod.fst
    (every law.foreign id (fun _ => rfl) e mem (c.flag x) () run)
  have loop (ops : List Op) :
      c.flag x = c.flag (tail c.drop ops x) ∧
      observe c (c.flag x) (tail c.drop ops x) = result c x := by
    obtain ⟨stable,reply⟩ := drops c law ops x
    exact ⟨stable.symm,by rw [← stable]; exact reply⟩
  dsimp only [finish]
  cases h : e.mode with
  | inl other =>
    cases a : c.flag x with
    | false =>
      have q := loop e.normal
      rw [a] at q
      simp only [resume,h,q.1.symm,q.2,and_self]
    | true =>
      have q := loop other
      rw [a] at q
      simp only [resume,h,q.1.symm,q.2,and_self]
  | inr i =>
    simp only [resume,h] at flag
    rw [← flag]
    have q := loop e.normal
    rw [← flag] at q
    simp only [resume,h,q.1.symm,q.2,and_self]

#print axioms drops
#print axioms resume_exact
end NiuePay.InnerCleanup
