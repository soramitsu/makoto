import HostMixedReceiptLayout

/-! Decompose an actual equality to its projections only for
    declared records. An update contributes its assigned value
    only if the selected index is below the record width. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Fields

def piece (ty j : Nat) (b : Term) : Term :=
  match b with
  | .update _ i g t => if i = j then t else .field ty j g
  | .node _ .record xs => ((parts xs).getD [])[j]?.getD (.field ty j b)
  | _ => .field ty j b

def expand (p : Schema.Program) (vs : List Var) (t : Term) : List Term :=
  match t with
  | .bin .eq (.var (.free i (.Struct ty))) b =>
    match p.types[ty]? with
    | some (.Struct d) =>
      if declared vs i ty then
        (List.range d.fields.length).map fun j =>
          .bin .eq (.field ty j (.var (.free i (.Struct ty)))) (piece ty j b)
      else [t]
    | _ => [t]
  | _ => [t]

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {ty j : Nat} {b : Term}

theorem values (xs : List Term) :
    ((xs.foldr Term.cons .nil).val p ρ).children = xs.map (fun t => t.val p ρ) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem correct (lo : j < (b.val p ρ).children.length) :
    (piece ty j b).val p ρ = ((b.val p ρ).children[j]?).getD .unit := by
  unfold piece
  split
  · rename_i k i x t
    simp only [Term.valUpdate,Image.childrenNode,List.length_set] at lo ⊢
    by_cases eq : i = j
    · subst i
      simp [List.getElem?_set_self lo]
    simp [eq,List.getElem?_set_ne eq]
  · rename_i k xs
    cases h : parts xs with
    | none => rfl
    | some vs =>
      cases h' : vs[j]? with
      | none => simp only [Option.getD_some,h',Option.getD_none,Term.valField]
      | some t =>
        simp only [Option.getD_some,h',← unpacked h,Term.valNode,Image.childrenNode,values,
          List.getElem?_map,Option.map_some]
  · rfl

theorem expanded {t : Term} {vs : List Var} (typed : Appropriate p ρ vs)
    (given : t.holds p ρ) : Agreement.TrueAt p ρ (expand p vs t) := by
  intro h mem
  unfold expand at mem
  split at mem
  · rename_i i ty b
    split at mem
    · rename_i d found
      split at mem
      · rename_i known
        obtain ⟨_,xs,hit,val,len,_⟩ := layout typed known
        rw [found] at hit
        cases hit
        obtain ⟨j,inside,rfl⟩ := List.mem_map.mp mem
        simp only [Term.holdsEq,Term.valVar] at given
        have lo : j < (b.val p ρ).children.length := by
          rw [← given,val,Image.childrenNode,len]
          exact List.mem_range.mp inside
        simp only [Term.holdsEq,Term.valField,Term.valVar,given,correct lo]
      · cases List.mem_singleton.mp mem; exact given
    · cases List.mem_singleton.mp mem; exact given
  · cases List.mem_singleton.mp mem; exact given

end Receipts.Fields

#print axioms Receipts.Fields.values
#print axioms Receipts.Fields.correct
#print axioms Receipts.Fields.expanded
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
