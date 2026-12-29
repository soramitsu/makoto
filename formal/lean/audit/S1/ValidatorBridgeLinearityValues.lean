import ValidatorBridgeLinearityStatic

/-! A negative search excludes marked records at every node of an
    actual typed Raw value. A non-linear value can still own storage.
    For truncation those owners must be precisely the discarded suffix. -/
namespace Makoto.S1.ValidatorBridge.Linearity
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Raw.Full

def unmarked (p : Program) : Kind → Nat → Bool
  | .record i,_ => !marked p (.Struct i)
  | _,_ => true

variable {p : Program} {t : Ty} {h : Bool} {v : Value}

theorem clear (ok : Static.Has p h t v) (no : ¬Linear p t) :
    v.every (unmarked p) = true := by
  induction ok with
  | gap | unit | bit | number | none => simp [empty,unit,Value.every,unmarked]
  | box _ ih | some _ ih =>
    simp only [Value.every,unmarked,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
      id_eq,Bool.and_true,Bool.true_and]
    exact ih fun yes => no (carry yes rfl)
  | array _ ih | slice _ _ ih | vec _ _ ih =>
    simp [Value.every,unmarked]
    exact fun x atX => ih x atX fun yes => no (carry yes rfl)
  | record atI len _ ih =>
    simp only [Value.every,unmarked,Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true]
    constructor
    · exact Bool.eq_false_iff.mpr fun yes => no ((unfoldLinear).mpr (.inl yes))
    simp
    intro x inside
    obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp inside
    have lt := (List.getElem?_eq_some_iff.mp here).choose
    rw [len] at lt
    exact ih k x _ here (List.getElem?_eq_getElem lt) fun yes =>
      no ((record atI).mpr (.inr ⟨_,List.getElem_mem lt,yes⟩))
  | @variant i k d xs atI _ len _ ih =>
    simp [Value.every,unmarked]
    intro x inside
    obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp inside
    have lt := (List.getElem?_eq_some_iff.mp here).choose
    rw [len] at lt
    obtain ⟨u,there⟩ : ∃ u, ((d.payloads[k]?).getD [])[j]? = some u :=
      ⟨_,List.getElem?_eq_getElem lt⟩
    apply ih j x u here there
    intro yes
    cases idx : d.payloads[k]? with
    | none => simp [idx] at there
    | some ts =>
      simp only [idx,Option.getD_some] at there
      exact no ((variant atI).mpr ⟨ts,List.mem_of_getElem? idx,u,List.mem_of_getElem? there,yes⟩)
  | refined atI _ ih => exact ih fun yes => no ((refinement atI).mpr yes)

#print axioms clear
end Makoto.S1.ValidatorBridge.Linearity
