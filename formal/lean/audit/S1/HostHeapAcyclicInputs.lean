import HostHeapAcyclicCursor

/-! Derive input storage validity from the original admissibility
    judgment. Exclude external vectors, whose labels are not constrained
    by their type. Keep boxes, records, payloads and slices. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def safeType (p : Schema.Program) : Nat → Schema.Ty → Bool
  | 0,_ => false
  | _+1,.Unit | _+1,.Bool | _+1,.Int _ => true
  | n+1,.Box t | n+1,.Option t | n+1,.Array t _ | n+1,.Slice t => safeType p n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => d.fields.all fun f => safeType p n f.ty
    | _ => false
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => d.payloads.all fun ts => ts.all (safeType p n)
    | _ => false
  | n+1,.Refined i => match p.types[i]? with
    | some (.Refine d) => safeType p n d.base
    | _ => false
  | _+1,_ => false

def signature (p : Schema.Program) (f : Func) : Bool :=
  (List.range f.params.length).all fun i => f.locals[i]?.any fun d => safeType p 64 d.ty

variable {p : Schema.Program} {f : Func} {n : Nat} {ty : Schema.Ty}
    {v : Full.Value} {args : List Full.Value}

private theorem tree {k : Kind} {xs : List Full.Value} (root : label k xs.length = true)
    (good : ∀ x ∈ xs, x.every label = true) : (Full.Value.node k xs).every label = true := by
  simpa [Full.Value.every,root,List.all_eq_true] using good

theorem labelled (plain : safeType p n ty = true) (ok : Static.Has p false ty v) :
    v.every label = true := by
  induction n generalizing ty v with
  | zero => contradiction
  | succ n ih =>
    cases ok with
    | gap => contradiction
    | unit | bit | none | number => simp [Full.Value.every,label,Full.unit]
    | vec => contradiction
    | box inner | some inner =>
      apply tree rfl
      intro x inside
      rw [List.mem_singleton] at inside
      subst x
      exact ih plain inner
    | array all | slice _ all =>
      exact tree rfl fun x mem => ih plain (all x mem)
    | record found len all =>
      simp only [safeType,found,List.all_eq_true] at plain
      refine tree rfl (fun x inside => ?_)
      obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp inside
      have lt : k < _ := (List.getElem?_eq_some_iff.mp here).choose
      rw [len] at lt
      exact ih (plain _ (List.getElem_mem lt)) (all k x _ here (List.getElem?_eq_getElem lt))
    | @variant _ j d xs found _ len all =>
      simp only [safeType,found,List.all_eq_true] at plain
      refine tree rfl (fun x inside => ?_)
      obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp inside
      have lt : k < _ := (List.getElem?_eq_some_iff.mp here).choose
      rw [len] at lt
      obtain ⟨t,there⟩ : ∃ t, ((d.payloads[j]?).getD [])[k]? = some t :=
        ⟨_,List.getElem?_eq_getElem lt⟩
      refine ih ?_ (all k x t here there)
      cases row : d.payloads[j]? with
      | none => simp [row] at there
      | some ts =>
        simp only [row,Option.getD_some] at there
        exact plain ts (List.mem_of_getElem? row) _ (List.mem_of_getElem? there)
    | refined found inner =>
      simp only [safeType,found] at plain
      exact ih plain inner

theorem arguments (types : signature p f = true) (good : Static.Admissible p f args) :
    args.all (Full.Value.every label) = true := by
  apply List.all_eq_true.mpr
  intro v mem
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp mem
  have lt : i < f.params.length := by
    rw [← good.count]
    exact (List.getElem?_eq_some_iff.mp at').choose
  have hit := List.all_eq_true.mp types i (List.mem_range.mpr lt)
  simp only [Option.any_eq_true] at hit
  obtain ⟨d,decl,check⟩ := hit
  exact labelled check (Static.fitsHas (good.typed i v d at' decl))

#print axioms labelled
#print axioms arguments
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
