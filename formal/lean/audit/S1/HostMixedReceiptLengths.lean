import HostMixedReceiptRows

/-! As in crates/kamotsu/src/native_proof/lower.rs, reason about sequence
    lengths as integers. Preserve scalar names and length names separately.
    A shifted binder carries either the original value or its length, never
    the other one. The proof holds for every interpretation and valuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Lengths

def shift (entry : Var × Nat) : Var :=
  let (x,j) := entry
  if (Raw.Full.Goal.Cert.declared x.ty).isSome then {x with id := 2*j}
  else ⟨2*j+1,.MathInt,x.role⟩

def project (xs : List Var) (ρ : Valuation) : Valuation
  | .free j _ =>
    match xs[j / 2]? with
    | none => .unit
    | some x =>
      if j % 2 = 0 then ρ x.name else .int (ρ x.name).children.length
  | .bound i => ρ (.bound i)

variable {xs : List Var} {n : Nat} {x : Var} {ρ : Valuation}

theorem even (slot : xs[n]? = some x) (ty : Schema.Ty) :
    project xs ρ (.free (2*n) ty) = ρ x.name := by
  simp [project,show 2*n/2 = n by omega,slot]

theorem odd (slot : xs[n]? = some x) :
    project xs ρ (.free (2*n+1) .MathInt) = .int (ρ x.name).children.length := by
  simp [project,show (2*n+1)/2 = n by omega,show (2*n+1)%2 = 1 by omega,slot]

theorem all {p : Schema.Program}
    (bound : ∀ v ∈ xs, Fit p false v.ty (ρ v.name)) :
    ∀ v ∈ xs.zipIdx.map shift, Fit p false v.ty (project xs ρ v.name) := by
  intro v mem
  obtain ⟨⟨x,j⟩,hit,rfl⟩ := List.mem_map.mp mem
  have slot := List.mk_mem_zipIdx_iff_getElem?.mp hit
  simp only [shift]
  split
  · exact (even (ρ := ρ) slot x.ty).symm ▸ bound x (List.mem_of_getElem? slot)
  · change Fit p false .MathInt (project xs ρ (.free (2*j+1) .MathInt))
    rw [odd slot]
    exact .math

def atom (xs : List Var) (v : Raw.Full.Goal.Name) (len : Bool) : Option Term := do
  let i ← free xs v
  let x ← xs[i]?
  return .var (if len then .free (2*i+1) .MathInt else .free (2*i) x.ty)

def literal : Schema.Ty → Raw.Full.Goal.Label → Term → Option Term
  | .Bool, .bool b, .nil => some (.node .Bool (.bool b) .nil)
  | _,_,_ => none

def length (xs : List Var) : Term → Option Term
  | .var n => atom xs n true
  | .node _ .list .nil => some (.int 0)
  | _ => none

def rewrite (xs : List Var) : Term → Option Term
  | .var n => atom xs n false
  | .len a => length xs a
  | .int j => some (.int j)
  | .prop b => some (.prop b)
  | .node ty l rest => literal ty l rest
  | .bin op a b => do return .bin op (← rewrite xs a) (← rewrite xs b)
  | .not a => (.not ·) <$> rewrite xs a
  | .neg a => (.neg ·) <$> rewrite xs a
  | .test b a => (.test b ·) <$> rewrite xs a
  | _ => none

variable [Meaning] {p : Schema.Program} {t u : Term}

theorem atomSem {v : Raw.Full.Goal.Name} {len : Bool} (ok : atom xs v len = some u) :
    u.sem p (project xs ρ) =
      (if len then Term.len (.var v) else .var v).sem p ρ := by
  simp only [atom,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨i,hit,x,slot,rfl⟩ := ok
  obtain ⟨y,found,rfl⟩ := freeIndex hit
  cases Option.some.inj (slot.symm.trans found)
  cases len
  · exact congrArg (fun a => (a,False)) (even slot x.ty)
  exact congrArg (fun a => (a,False)) (odd slot)

theorem preserved (ok : rewrite xs t = some u) : u.sem p (project xs ρ) = t.sem p ρ := by
  induction t generalizing u <;> try contradiction
  case var => exact atomSem (len := false) ok
  case int => cases Option.some.inj ok; rfl
  case prop => cases Option.some.inj ok; rfl
  case node ty l rest ih =>
    rw [rewrite] at ok
    unfold literal at ok
    split at ok <;> try contradiction
    cases Option.some.inj ok
    rfl
  case bin op a b ha hb =>
    simp only [rewrite,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨a',pa,b',pb,rfl⟩ := ok
    simp only [Term.sem,ha pa,hb pb]
  case not a ih =>
    obtain ⟨_,part,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Term.sem,ih part]
  case neg a ih =>
    obtain ⟨_,part,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Term.sem,ih part]
  case test b a ih =>
    obtain ⟨_,part,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Term.sem,ih part]
  case len a ih =>
    rw [rewrite] at ok
    unfold length at ok
    split at ok <;> try contradiction
    · exact atomSem (len := true) ok
    cases Option.some.inj ok
    rfl

end Receipts.Lengths

#print axioms Receipts.Lengths.even
#print axioms Receipts.Lengths.odd
#print axioms Receipts.Lengths.all
#print axioms Receipts.Lengths.atomSem
#print axioms Receipts.Lengths.preserved
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
