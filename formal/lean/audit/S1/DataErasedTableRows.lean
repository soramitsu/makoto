import DataErasedTableStack

/-! Compute the complete list of questions for the selected bodies.
    A successful enumeration also checks all static judgments and
    every call layer. Every present body has a result, including those
    with no questions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

abbrev Rows := List (Nat × List Obligation)

def row (p : Program) (level : Nat → Nat) (fuel : Nat) :
    Func × Nat → Option (Nat × List Obligation)
  | (f,i) => do
    match f.body with
    | none => return (i,[])
    | some code =>
      guard (f.mayDiverge || (calleesIn code).all fun j => decide (j = i ∨ level j < level i))
      return (i,← questions (table p) (layout f) code fuel)

def inspect (rule : Calls.Rule) (p : Program) (level : Nat → Nat) (fuel : Nat) : Option Rows := do
  guard (Calls.accepts rule (table p))
  p.fns.zipIdx.mapM (row p level fuel)

def generate (bs : List UInt8) (keep : Nat → Bool) (level : Nat → Nat) (fuel : Nat) :
    Option (Program × Rows) := do
  let p ← Erased.read bs
  let rows ← inspect Calls.values (retain p keep) level fuel
  return (p,rows)

variable {p : Program} {f : Func} {i fuel : Nat} {rows : Rows}
    {level : Nat → Nat} {rule : Calls.Rule}

theorem atMember {α β : Type} {xs : List α} {ys : List β} {run : α → Option β}
    (done : xs.mapM run = some ys) (x : α) (mem : x ∈ xs) :
    ∃ y ∈ ys, run x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at done
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
    obtain ⟨b,first,ys,rest,rfl⟩ := done
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨b,.head _,first⟩
    · obtain ⟨y,inside,step⟩ := ih rest tail
      exact ⟨y,.tail _ inside,step⟩

theorem accepted (ok : inspect rule p level fuel = some rows) :
    Calls.accepts rule (table p) = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  exact ok.choose_spec.1

theorem bodyRow (ok : inspect rule p level fuel = some rows)
    (index : p.fns[i]? = some f) {code : Block} (body : f.body = some code) :
    (f.mayDiverge = false → ∀ j ∈ calleesIn code, j = i ∨ level j < level i) ∧
    ∃ gs, (i,gs) ∈ rows ∧ questions (table p) (layout f) code fuel = some gs := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,_,made⟩ := ok
  obtain ⟨_,mem,out⟩ := atMember made (f,i) (List.mem_zipIdx_iff_getElem?.mpr index)
  simp only [row,body,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at out
  obtain ⟨_,levels,gs,done,rfl⟩ := out
  refine ⟨fun finite j seen => ?_,gs,mem,done⟩
  simp only [finite,Bool.false_or] at levels
  exact of_decide_eq_true (List.all_eq_true.mp levels j seen)

theorem layers (ok : inspect rule p level fuel = some rows) : Layered (table p) level := by
  intro i g code index body finite
  obtain ⟨f,slot,rfl⟩ := restored index
  obtain ⟨raw,decl,rfl⟩ := Option.map_eq_some_iff.mp body
  rw [calleeSlots]
  exact (bodyRow ok slot decl).1 finite

variable [Meaning]

def All (p : Program) (rows : Rows) : Prop := ∀ item ∈ rows, ∀ g ∈ item.2, g.Valid p

theorem coverage (ok : inspect rule p level fuel = some rows)
    (valid : All (table p) rows) : Covered (table p) fuel := by
  intro i g code index body
  obtain ⟨f,slot,rfl⟩ := restored index
  obtain ⟨raw,decl,rfl⟩ := Option.map_eq_some_iff.mp body
  obtain ⟨gs,mem,done⟩ := (bodyRow ok slot decl).2
  exact ⟨raw,gs,rfl,done,valid (i,gs) mem⟩

#print axioms atMember
#print axioms accepted
#print axioms bodyRow
#print axioms layers
#print axioms coverage
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
