import ValidatorBridgeSpecWalk
import ValidatorBridgeSpecClosure
import ValidatorBridgeSpecStrict

/-! The specification graph of makoto-validate/src/dependencies.rs.
    Include intermediate and binder types, then chase all named type
    definitions to collect the specification calls in their predicates.
    Only a measured syntactic self call in a body is omitted. -/
namespace Makoto.S1.ValidatorBridge.Specification
open Schema Pending
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- Named types reachable through a type expression. Handles have no
    logical contents in this check. -/
def named : Ty → List Nat
  | .Struct i | .Enum i | .Refined i => [i]
  | .Array a _ | .Slice a | .Seq a | .Option a | .Box a | .Shared a | .Vec a | .MathSet a => named a
  | .MathMap k v => named k ++ named v
  | .Mutex _ | .Atomic _ | .Task _ | .Unit | .Bool | .Int _ | .MathInt | .MathNat => []

def pattern : SpecPattern → List Ty
  | .Some (some b) => [b.ty]
  | .Bind _ bs => bs.filterMap (fun b => b.map Binder.ty)
  | _ => []

def guards : SpecKind → List Ty
  | .Forall bs _ | .Exists bs _ => bs.map Binder.ty
  | .Let b _ _ => [b.ty]
  | .Match _ as => as.flatMap fun a => pattern a.pattern
  | _ => []

def touched (e : Spec) := named e.ty ++ (guards e.kind).flatMap named

def call (direct : Option Nat) (e : Spec) : Option Nat := match e.kind with
  | .Call i _ => if some i = direct then none else some i
  | _ => none

def inspect : TypeDef → Row
  | .Struct s => ⟨s.fields.flatMap (fun f => named f.ty),[]⟩
  | .Enum e =>
    let variants := List.range (e.variants.length % 2^32)
    ⟨variants.flatMap (fun k => (e.payloads.getD k []).flatMap named),[]⟩
  | .Refine r =>
    let es := Syntax.nodes r.pred
    ⟨named r.base ++ es.flatMap touched,es.filterMap (call none)⟩

def direct (i : Nat) (f : SpecFn) : Option Nat :=
  if f.recursive && !f.decreases.isEmpty then some (i % 2^32) else none

def requirements (f : SpecFn) : List Spec :=
  f.requires.flatMap (fun c => Syntax.nodes c.prop) ++ f.decreases.flatMap Syntax.nodes

def seed (i : Nat) (f : SpecFn) : Row :=
  let parameters := f.params.flatMap fun k => (f.locals[k]?).toList.flatMap fun l => named l.ty
  let first := requirements f
  let body := Syntax.nodes f.body
  ⟨parameters ++ named f.ret ++ first.flatMap touched ++ body.flatMap touched,
   first.filterMap (call none) ++ body.filterMap (call (direct i f))⟩

def row (p : Schema.Program) (i : Nat) (f : SpecFn) : List Nat :=
  (close (p.types.map inspect) (seed i f)).calls.reverse

def graph (p : Schema.Program) : Graph := Strict.table p.specFns (row p)

def Calls (e : Spec) (j : Nat) : Prop := ∃ node ∈ Syntax.nodes e, ∃ args, node.kind = .Call j args

/-- Calls in requirements, measures or reachable predicates are present
    even when the declaration is recursive and has a decreasing argument. -/
def DependsOn (p : Schema.Program) (i : Nat) (f : SpecFn) (j : Nat) : Prop :=
  (∃ c ∈ f.requires, Calls c.prop j) ∨
  (∃ d ∈ f.decreases, Calls d j) ∨
  (Calls f.body j ∧ some j ≠ direct i f) ∨
  ∃ k r, Reached (p.types.map inspect) (seed i f) k ∧
    p.types[k]? = some (.Refine r) ∧ Calls r.pred j

variable {p : Schema.Program} {f : SpecFn} {i j k : Nat}

private theorem call_iff {node : Spec} {d : Option Nat} :
    call d node = some j ↔ (∃ args, node.kind = .Call j args) ∧ some j ≠ d := by
  unfold call
  cases node.kind <;> simp
  exact ⟨fun ⟨ne,eq⟩ => ⟨eq,eq ▸ ne⟩,fun ⟨eq,ne⟩ => ⟨eq.symm ▸ ne,eq⟩⟩

private theorem collected {e : Spec} {d : Option Nat} :
    j ∈ (Syntax.nodes e).filterMap (call d) ↔ Calls e j ∧ some j ≠ d := by
  simp only [List.mem_filterMap,call_iff,Calls]
  constructor
  · rintro ⟨x,mem,hit,ne⟩
    exact ⟨⟨x,mem,hit⟩,ne⟩
  · rintro ⟨⟨x,mem,hit⟩,ne⟩
    exact ⟨x,mem,hit,ne⟩

private theorem declared :
    j ∈ (seed i f).calls ↔ (∃ c ∈ f.requires, Calls c.prop j) ∨
      (∃ d ∈ f.decreases, Calls d j) ∨ (Calls f.body j ∧ some j ≠ direct i f) := by
  simp only [seed,requirements,List.mem_append,List.filterMap_append,List.filterMap_flatMap,
    List.mem_flatMap,collected]
  simp [or_assoc]

private theorem inherited :
    j ∈ (Pending.row (p.types.map inspect) k).calls ↔
      ∃ r, p.types[k]? = some (.Refine r) ∧ Calls r.pred j := by
  simp only [Pending.row,List.getD,List.getElem?_map]
  cases p.types[k]? with
  | none => simp
  | some defn => cases defn <;> simp [inspect,call_iff,Calls]

theorem row_iff : j ∈ row p i f ↔ DependsOn p i f j := by
  rw [row,List.mem_reverse,depends_iff]
  simp only [Depends,DependsOn,declared,inherited,or_assoc]
  exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    ⟨fun ⟨k,touched,r,ty,hit⟩ => ⟨k,r,touched,ty,hit⟩,
     fun ⟨k,r,touched,ty,hit⟩ => ⟨k,touched,r,ty,hit⟩⟩))

theorem ordered : (row p i f).Pairwise (· > ·) := List.pairwise_reverse.mpr Pending.ordered

theorem accepted_iff : Strict.check (graph p) = true ↔
    ∃ level, Strict.Decreases p.specFns (DependsOn p) level :=
  Strict.exact p.specFns (row p) (DependsOn p) (fun _ _ _ => row_iff)

#print axioms row_iff
#print axioms ordered
#print axioms accepted_iff
end Makoto.S1.ValidatorBridge.Specification
