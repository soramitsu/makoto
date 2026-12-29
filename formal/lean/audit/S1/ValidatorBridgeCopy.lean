import ValidatorBridgeLinearity

/-! Structural Copy search. Records are consulted by their flag.
    The two checks that justify that flag belong to type formation.
    An enum or refinement edge must fit a finite derivation, so an
    active dependency on the current type fails the search. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Copy
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192


/-- Local part of the validator's Copy test. -/
def allowed (p : Program) : Ty → Bool
  | .Unit | .Bool | .Int _ | .MathInt | .MathNat | .Seq _ | .MathMap _ _ | .MathSet _ => true
  | .Array t _ | .Option t => allowed p t
  | .Struct i => match p.types[i]? with
    | some (.Struct d) => d.copy
    | _ => false
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => decide (d.origin ≠ some .FnType)
    | _ => false
  | .Refined i => match p.types[i]? with
    | some (.Refine _) => true
    | _ => false
  | _ => false

def inspect : Ty → Option Nat
  | .Array t _ | .Option t => inspect t
  | .Enum i | .Refined i => some i
  | _ => none

def search (p : Program) : Nat → List Nat → Ty → Bool
  | 0,_,t => allowed p t && (inspect t).isNone
  | n+1,ids,t =>
    allowed p t && (inspect t).all fun i =>
      ids.contains i && (row p i).all (search p n (ids.erase i))

def check (p : Program) (t : Ty) : Bool :=
  search p p.types.length (List.range p.types.length) t

/-- Independent positive judgment without a visited set. Height is
    an upper bound on nested references to enums or refinements. -/
inductive Proof (p : Program) : Ty → Nat → Prop where
  | stop {t n} : allowed p t = true → inspect t = none → Proof p t n
  | follow {t i n} : allowed p t = true → inspect t = some i →
      (∀ u ∈ row p i, Proof p u n) → Proof p t (n+1)

def Valid (p : Program) (t : Ty) : Prop := ∃ k, Proof p t k

variable {p : Program} {t u : Ty} {n m i j fuel : Nat} {ids : List Nat}

theorem searched (yes : search p fuel ids t = true) : Proof p t fuel := by
  induction fuel generalizing ids t with
  | zero =>
    simp only [search,Bool.and_eq_true,Option.isNone_iff_eq_none] at yes
    exact .stop yes.1 yes.2
  | succ fuel ih =>
    cases h : inspect t with
    | none => exact .stop (Bool.and_eq_true_iff.mp yes).1 h
    | some i =>
      simp only [search,h,Bool.and_eq_true,Option.all_some,List.all_eq_true] at yes
      exact .follow yes.1 h fun x member => ih (yes.2.2 x member)

theorem inTable (ok : allowed p t = true) (tag : inspect t = some i) : i < p.types.length := by
  induction t <;> simp only [allowed,inspect,Option.some.injEq,reduceCtorEq] at tag ok <;>
    try contradiction
  case Enum | Refined =>
    subst i
    split at ok <;> try contradiction
    rename_i found
    exact (List.getElem?_eq_some_iff.mp found).choose
  all_goals apply_assumption <;> assumption

theorem least (proof : Proof p t n) :
    ∃ k ≤ n, Proof p t k ∧ ∀ j, j < k → ¬Proof p t j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases shorter : ∃ k, k < n ∧ Proof p t k
    · obtain ⟨k,lt,sub⟩ := shorter
      obtain ⟨j,le,small,first⟩ := ih k lt sub
      exact ⟨j,by omega,small,first⟩
    exact ⟨n,Nat.le_refl _,proof,fun m lt sub => shorter ⟨m,lt,sub⟩⟩

/-- Revisiting the name of a parent below it would give a smaller
    proof for that same parent. Thus a least proof survives every cut. -/
theorem survives (proof : Proof p t n) (minimal : ∀ j, j < n → ¬Proof p t j)
    (free : ∀ u j, j ≤ n → Proof p u j → ∀ i, inspect u = some i → i ∈ ids)
    (room : ids.length ≤ fuel) : search p fuel ids t = true := by
  induction n using Nat.strongRecOn generalizing t ids fuel with
  | ind n ih =>
    cases proof with
    | stop ok tag => cases fuel <;> simp [search,ok,tag]
    | @follow t i n ok tag children =>
      have active := free t _ (Nat.le_refl _) (.follow ok tag children) i tag
      have positive := List.length_pos_of_mem active
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [search,ok,tag,Option.all_some,List.contains_iff_mem,active,Bool.and_eq_true,
          true_and,List.all_eq_true]
        intro u inside
        obtain ⟨k,le,sub,first⟩ := least (children u inside)
        refine ih k (by omega) sub first ?_ ?_
        · intro v j small candidate id keyAt
          have fresh : id ≠ i := by
            rintro rfl
            cases candidate with
            | stop _ none => rw [none] at keyAt; contradiction
            | follow _ eq rowOk =>
              rw [keyAt] at eq
              cases eq
              exact minimal _ (by omega) (.follow ok tag rowOk)
          exact (List.mem_erase_of_ne fresh).mpr (free v j (by omega) candidate id keyAt)
        · rw [List.length_erase_of_mem active]; omega

theorem check_iff : check p t = true ↔ Valid p t := by
  refine ⟨fun yes => ⟨_,searched yes⟩,?_⟩
  rintro ⟨n,proof⟩
  obtain ⟨_,_,sub,first⟩ := least proof
  refine survives sub first ?_ (by simp)
  intro u j _ candidate i keyAt
  apply List.mem_range.mpr
  cases candidate with
  | stop ok | follow ok => exact inTable ok keyAt

#print axioms check_iff
end Makoto.S1.ValidatorBridge.Linearity.Copy
