import ValidatorBridgeSpecWalk
import ValidatorBridgeSpecClosure
import ValidatorBridgeSpecStrict

/-! Refinement predicate dependencies. Each refinement alias chain
    has at most one successor. Invalid and repeated IDs stop that walk.
    Only a coercion to a missing refinement can invoke its predicate. -/
namespace Makoto.S1.ValidatorBridge.Refinement
open Schema Pending Visitor
set_option autoImplicit false
set_option maxHeartbeats 2500000

def start (p : Schema.Program) : Ty → Row
  | .Refined i => match p.types[i]? with
    | some (.Refine _) => ⟨[i],[]⟩
    | _ => {}
  | _ => {}

def next (p : Schema.Program) : TypeDef → Row
  | .Refine r => start p r.base
  | _ => {}

def chain (p : Schema.Program) (t : Ty) : List Nat :=
  (close (p.types.map (next p)) (start p t)).types

inductive OnChain (p : Schema.Program) (t : Ty) : Nat → Prop
  | here {i r} (ty : t = .Refined i) (decl : p.types[i]? = some (.Refine r)) : OnChain p t i
  | parent {i j a b} (below : OnChain p t i) (decl : p.types[i]? = some (.Refine a))
      (base : a.base = .Refined j) (parentType : p.types[j]? = some (.Refine b)) : OnChain p t j

variable {p : Schema.Program} {t : Ty} {i j : Nat} {e : Spec} {d : TypeDef}

private theorem first_iff :
    i ∈ (start p t).types ↔ t = .Refined i ∧ ∃ r, p.types[i]? = some (.Refine r) := by
  cases t <;> simp [start]
  rename_i k
  by_cases same : k = i
  · subst k
    cases p.types[i]? with
    | none => simp
    | some defn => cases defn <;> simp
  · split <;> simp [same,Ne.symm same]

private theorem next_iff :
    j ∈ (Pending.row (p.types.map (next p)) i).types ↔
      ∃ a b, p.types[i]? = some (.Refine a) ∧
        a.base = .Refined j ∧ p.types[j]? = some (.Refine b) := by
  simp only [Pending.row,List.getD,List.getElem?_map]
  cases p.types[i]? with
  | none => simp
  | some defn =>
    cases defn <;> simp [next,first_iff]

theorem chain_iff : i ∈ chain p t ↔ OnChain p t i := by
  rw [chain,reached_iff]
  constructor
  · intro reached
    induction reached with
    | root hit =>
      obtain ⟨ty,r,decl⟩ := first_iff.mp hit
      exact .here ty decl
    | next _ hit child =>
      obtain ⟨a,b,decl,base,dest⟩ := next_iff.mp hit
      exact .parent child decl base dest
  · intro member
    induction member with
    | here ty decl => exact .root (first_iff.mpr ⟨ty,_,decl⟩)
    | parent _ decl base dest child => exact .next child (next_iff.mpr ⟨_,_,decl,base,dest⟩)

def missing (p : Schema.Program) (node : Spec) : List Nat :=
  match node.kind with
  | .Coerce operand =>
    let source := chain p operand.ty
    (chain p node.ty).filter fun i => !source.contains i
  | _ => []

def row (p : Schema.Program) (_ : Nat) : TypeDef → List Nat
  | .Refine r =>
    (collect [] ((Syntax.nodes r.pred).flatMap (missing p))).reverse
  | _ => []

def graph (p : Schema.Program) := Strict.table p.types (row p)

def Requires (p : Schema.Program) (_ : Nat) (d : TypeDef) (j : Nat) : Prop :=
  ∃ r, d = .Refine r ∧ ∃ node ∈ Syntax.nodes r.pred, ∃ operand,
    node.kind = .Coerce operand ∧ OnChain p node.ty j ∧ ¬ OnChain p operand.ty j

theorem missing_iff :
    j ∈ missing p e ↔ ∃ operand, e.kind = .Coerce operand ∧
      OnChain p e.ty j ∧ ¬ OnChain p operand.ty j := by
  unfold missing
  cases e.kind <;> simp [chain_iff]

theorem row_iff : j ∈ row p i d ↔ Requires p i d j := by
  cases d with
  | Struct | Enum => simp [row,Requires]
  | Refine r =>
    have lookup := (keys [] ((Syntax.nodes r.pred).flatMap (missing p)) (by simp)).2 j
    simp only [row,List.mem_reverse,lookup,List.mem_flatMap,missing_iff,Requires]
    simp

theorem ordered : (row p i d).Pairwise (· > ·) := by
  cases d with
  | Struct | Enum => simp [row]
  | Refine _ => exact List.pairwise_reverse.mpr (keys [] _ (by simp)).1

theorem accepted_iff : Strict.check (graph p) = true ↔
    ∃ level, Strict.Decreases p.types (Requires p) level :=
  Strict.exact p.types (row p) (Requires p) (fun _ _ _ => row_iff)

#print axioms chain_iff
#print axioms missing_iff
#print axioms row_iff
#print axioms ordered
#print axioms accepted_iff
end Makoto.S1.ValidatorBridge.Refinement
