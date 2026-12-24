import DispatchLink
import TopRelation

/-! Only actual dispatch outputs require a handler simulation. This
includes the incoming SEE before dispatch, which may be negative, and
the changed SEE passed to the instruction. -/
namespace NiuePay.TopControl.Relation
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
variable {α β : Type} {R : α → β → Prop}

structure Duties (R : α → β → Prop) (left : Execute α) (right : Execute β)
    (externalC : Handler α) (externalS : Handler β) : Prop where
  selected : ∀ symbol isa word before after fn args,
    instructionSet symbol = some isa →
    Dispatch.decode false isa word before = (after,.call fn args) →
    ∀ c s, State R c s → c.see = after → Result R (left fn args c) (right fn args s)
  external : ∀ symbol args, instructionSet symbol = none →
    ∀ c s, State R c s → Result R (externalC symbol args c) (externalS symbol args s)

variable {left : Execute α} {right : Execute β} {externalC : Handler α} {externalS : Handler β}

theorem link_handlers (h : Duties R left right externalC externalS) :
    Handlers R (connected left externalC true) (connected right externalS false) := by
  intro symbol args c s state
  unfold connected link
  cases name : instructionSet symbol with
  | none => exact h.external _ _ name _ _ state
  | some isa =>
    cases args with
    | nil => exact .outside .contract
    | cons pc rest =>
      cases rest with
      | nil => exact .outside .contract
      | cons word tail =>
        cases tail with
        | cons => exact .outside .contract
        | nil =>
          simp only [state.see,Dispatch.decode_eq]
          cases read : Dispatch.decode false isa word s.see with
          | mk after event =>
            have committed : State R {c with see := after} {s with see := after} :=
              ⟨state.regs,rfl,state.aux⟩
            cases event with
            | call fn xs => exact h.selected symbol isa word s.see after fn xs name read _ _ committed rfl
            | undefined => exact .thrown committed _
            | constrained => exact .thrown committed _

theorem dispatch (h : Duties R left right externalC externalS)
    (p : Program) (depth : Nat) (proc : Proc) (args : List Nat) {c s} (state : State R c s) :
    Result R (run p (connected left externalC true) depth proc args c)
      (run p (connected right externalS false) depth proc args s) :=
  programs (link_handlers h) p depth proc args state

abbrev Step (α : Type) := World α → Outcome α

/-- A bounded observer stops at the first thrown error, termination,
or boundary and includes that outcome in its history. -/
def record (one : Step α) : Nat → World α → List (Outcome α)
  | 0,_ => []
  | n+1,w =>
    let r := one w
    r :: match r with
      | .ok next _ _ => record one n next
      | _ => []

def Preserves (R : α → β → Prop) (first : Step α) (second : Step β) :=
  ∀ c s, State R c s → Result R (first c) (second s)

inductive Trace (R : α → β → Prop) : List (Outcome α) → List (Outcome β) → Prop where
  | nil : Trace R [] []
  | cons {x y xs ys} (related : Result R x y) (tail : Trace R xs ys) : Trace R (x::xs) (y::ys)

theorem Trace.project {γ : Type} {xs ys}
    (h : Trace R xs ys) (obsC : Outcome α → γ) (obsS : Outcome β → γ)
    (compatible : ∀ x y, Result R x y → obsC x = obsS y) :
    xs.map obsC = ys.map obsS := by
  induction h with
  | nil => rfl
  | cons pair _ ih => simp only [List.map_cons,compatible _ _ pair,ih]

theorem history {first : Step α} {second : Step β} (step : Preserves R first second)
    (n : Nat) {c s} (state : State R c s) :
    Trace R (record first n c) (record second n s) := by
  induction n generalizing c s with
  | zero => exact .nil
  | succ n ih =>
    rw [record,record]
    apply Trace.cons (step _ _ state)
    have related := step _ _ state
    generalize a : first c = x at related ⊢
    generalize b : second s = y at related ⊢
    cases related with
    | ok next _ _ => exact ih next
    | thrown | outside | stop => exact .nil

#print axioms link_handlers
#print axioms dispatch
#print axioms Trace.project
#print axioms history
end NiuePay.TopControl.Relation
