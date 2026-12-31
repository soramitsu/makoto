import ValidatorBridgeAdmission

/-! A genuine cycle in the type dependency graph fails at *every*
    finite unfolding bound. This includes indirection through a box.
    The stronger admission check retains the same type restriction. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission
open Schema Raw Raw.Full Static
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

/-- One unfolding edge of a type accepted by the data checker. -/
inductive Child (p : Schema.Program) : Ty → Ty → Prop where
  | box (t : Ty) : Child p (.Box t) t
  | option (t : Ty) : Child p (.Option t) t
  | array (t : Ty) (n : Nat) : Child p (.Array t n) t
  | slice (t : Ty) : Child p (.Slice t) t
  | vec (t : Ty) : Child p (.Vec t) t
  | field {k : Nat} {d : StructDef} {a : FieldDef}
      (found : p.types[k]? = some (.Struct d)) (mem : a ∈ d.fields) :
      Child p (.Struct k) a.ty
  | variant {k : Nat} {d : EnumDef} {row : List Ty} {t : Ty}
      (found : p.types[k]? = some (.Enum d)) (mem : row ∈ d.payloads) (hit : t ∈ row) :
      Child p (.Enum k) t
  | refine {k : Nat} {d : RefineDef} (found : p.types[k]? = some (.Refine d)) :
      Child p (.Refined k) d.base

/-- At least one edge. A scalar type does not contain a cycle. -/
inductive Path (p : Schema.Program) : Ty → Ty → Prop where
  | one {t u : Ty} (step : Child p t u) : Path p t u
  | next {t u v : Ty} (step : Child p t u) (tail : Path p u v) : Path p t v

variable {p : Schema.Program} {f : Func} {t u : Ty} {n i : Nat} {d : LocalDecl}

theorem descends (step : Child p t u) (ok : bounded p (n+1) t = true) :
    bounded p n u = true := by
  cases step with
  | box | option | array | slice | vec => exact ok
  | field found mem =>
    simp only [bounded,found,List.all_eq_true] at ok
    exact ok _ mem
  | variant found mem hit =>
    simp only [bounded,found,List.all_eq_true] at ok
    exact ok _ mem _ hit
  | refine found => simpa only [bounded,found] using ok

theorem shorter (path : Path p t u) (ok : bounded p n t = true) :
    ∃ k < n, bounded p k u = true := by
  induction path generalizing n with
  | one step =>
    cases n with
    | zero => contradiction
    | succ n => exact ⟨n,Nat.lt_succ_self _,descends step ok⟩
  | next step _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨k,small,good⟩ := ih (descends step ok)
      exact ⟨k,Nat.lt_succ_of_lt small,good⟩

theorem cyclic (path : Path p t t) (bound : Nat) : bounded p bound t = false := by
  induction bound using Nat.strongRecOn with
  | ind n ih =>
    cases h : bounded p n t with
    | false => rfl
    | true =>
      obtain ⟨k,less,smaller⟩ := shorter path h
      rw [ih k less] at smaller
      contradiction

theorem reachesCycle (edge : Path p t u) (cycle : Path p u u) (bound : Nat) :
    bounded p bound t = false := by
  cases h : bounded p bound t with
  | false => rfl
  | true =>
    obtain ⟨k,_,smaller⟩ := shorter edge h
    rw [cyclic cycle k] at smaller
    contradiction

theorem localBound (ok : Static.function p f = true) (slot : f.locals[i]? = some d) :
    bounded p 64 d.ty = true := by
  simp only [Static.function,Bool.and_eq_true,List.all_eq_true] at ok
  exact (ok.1.1.1.2 d (List.mem_of_getElem? slot)).1.2

theorem noCycle (ok : Static.function p f = true)
    (root : f.ret = t ∨ ∃ (j : Nat) (a : LocalDecl), f.locals[j]? = some a ∧ a.ty = t)
    (reach : t = u ∨ Path p t u) : ¬ Path p u u := by
  have top : bounded p 64 t = true := by
    rcases root with rfl|⟨_,_,slot,rfl⟩
    · exact (closedOf ok).ret
    exact localBound ok slot
  intro loop
  rcases reach with rfl|edge
  · simp only [cyclic loop 64] at top
    contradiction
  rw [reachesCycle edge loop 64] at top
  contradiction

#print axioms descends
#print axioms shorter
#print axioms cyclic
#print axioms reachesCycle
#print axioms localBound
#print axioms noCycle
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission
