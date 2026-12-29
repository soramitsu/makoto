import DataErasedTableEntry

/-! A change in executable bodies can change the slice bound by
    changing the language version. For the same bound and type table,
    all carrier interpretations are preserved. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Compatible (p q : Program) : Prop where
  types : p.types = q.types
  width : wide p = wide q

namespace Compatible
variable {p q : Program} {m : Bool} {ty : Ty} {d : Image}

theorem symm (h : Compatible p q) : Compatible q p := ⟨h.types.symm,h.width.symm⟩

theorem limit (h : Compatible p q) : most p = most q := by
  funext ty
  simp only [most,h.width]

theorem carry (h : Compatible p q) (fit : Fit p m ty d) : Fit q m ty d := by
  induction fit with
  | unit => exact .unit
  | bool => exact .bool
  | math => exact .math
  | int ok => exact .int ok
  | box _ ih => exact .box ih
  | list len _ ih => exact .list len ih
  | slice len _ ih => exact .slice (by rw [← h.limit]; exact len) ih
  | none => exact .none
  | some _ ih => exact .some ih
  | record decl len _ ih => exact .record (by rw [← h.types]; exact decl) len ih
  | variant decl k len _ ih => exact .variant (by rw [← h.types]; exact decl) k len ih

theorem fits (h : Compatible p q) : Fit p m ty d ↔ Fit q m ty d := ⟨h.carry,h.symm.carry⟩

theorem strip (h : Compatible p q) : Static.strip p = Static.strip q := by
  funext n
  induction n with
  | zero => funext t; rfl
  | succ n ih =>
    funext t
    cases t <;> try rfl
    simp only [Static.strip,h.types,ih]

theorem boolean (h : Compatible p q) : isBool p = isBool q := by
  funext t
  simp only [isBool,h.strip]

theorem empty (h : Compatible p q) : zero p = zero q := by
  funext n
  induction n with
  | zero => funext t; rfl
  | succ n ih =>
    funext t
    cases t <;> try rfl
    all_goals simp only [zero,h.types,ih]

theorem initial (h : Compatible p q) : default p = default q := by
  funext t
  simp only [default,h.empty]

theorem field (h : Compatible p q) : Goal.inside p = Goal.inside q := by
  funext t k i d
  simp only [Goal.inside,h.initial,payloadType,Static.payload,h.strip,h.types]

theorem parts (h : Compatible p q) : View.parts p = View.parts q := by
  funext t k d bs
  induction bs with
  | nil => funext i v; rfl
  | cons b bs ih =>
    funext i v
    cases b <;> simp only [View.parts,h.field,ih]

theorem names (h : Compatible p q) : View.names p = View.names q := by
  funext t d pat v
  simp only [View.names,h.parts]

#print axioms carry
#print axioms field
#print axioms names
end Compatible
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table
