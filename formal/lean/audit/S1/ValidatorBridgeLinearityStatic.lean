import ValidatorBridgeLinearity
import DataCallCheck

/-! Relate the complete traversal to the bounded component test used
    by the static data checker. The implication from a positive bounded
    search is unconditional. For equivalence, that checker's own type
    bound is essential. -/
namespace Makoto.S1.ValidatorBridge.Linearity
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Raw.Full

variable {p : Program} {t u : Ty} {n i : Nat}

theorem wrapper (same : peel t = peel u) : Linear p t ↔ Linear p u := by
  rw [unfoldLinear,unfoldLinear (t := u)]
  simp only [marked,key,same]

theorem carry (yes : Linear p t) (same : peel t = peel u) : Linear p u := (wrapper same).mp yes

theorem record {d : StructDef} (atI : p.types[i]? = some (.Struct d)) :
    Linear p (.Struct i) ↔ d.linear = true ∨ ∃ f ∈ d.fields, Linear p f.ty := by
  rw [unfoldLinear]
  simp [marked,key,peel,row,atI]
  constructor
  · rintro (a | ⟨_,⟨f,m,rfl⟩,h⟩)
    · exact .inl a
    exact .inr ⟨f,m,h⟩
  · rintro (a | ⟨f,m,h⟩)
    · exact .inl a
    exact .inr ⟨_,⟨f,m,rfl⟩,h⟩

theorem variant {d : EnumDef} (atI : p.types[i]? = some (.Enum d)) :
    Linear p (.Enum i) ↔ ∃ ts ∈ d.payloads, ∃ t ∈ ts, Linear p t := by
  rw [unfoldLinear]
  simp only [marked,key,peel,row,atI,Option.some.injEq,Bool.false_eq_true,false_or,
    exists_eq_left',List.mem_flatten]
  constructor
  · rintro ⟨t,⟨ts,a,b⟩,yes⟩
    exact ⟨ts,a,t,b,yes⟩
  · rintro ⟨ts,a,t,b,yes⟩
    exact ⟨t,⟨ts,a,b⟩,yes⟩

theorem refinement {d : RefineDef} (atI : p.types[i]? = some (.Refine d)) :
    Linear p (.Refined i) ↔ Linear p d.base := by
  rw [unfoldLinear]
  simp [marked,key,peel,row,atI]

theorem staticFound (yes : Static.linear p n t = true) : Linear p t := by
  induction n generalizing t with
  | zero => simp [Static.linear] at yes
  | succ n ih =>
    cases t <;> simp only [Static.linear] at yes <;> try contradiction
    case Struct i =>
      split at yes <;> try contradiction
      rename_i d atI
      apply (record atI).mpr
      simp only [Bool.or_eq_true,List.any_eq_true] at yes
      exact yes.imp_right fun ⟨f,m,h⟩ => ⟨f,m,ih h⟩
    case Enum i =>
      split at yes <;> try contradiction
      rename_i d atI
      simp only [List.any_eq_true] at yes
      obtain ⟨ts,a,t,b,h⟩ := yes
      exact (variant atI).mpr ⟨ts,a,t,b,ih h⟩
    case Refined i =>
      split at yes <;> try contradiction
      rename_i d atI
      exact (refinement atI).mpr (ih yes)
    all_goals exact carry (ih yes) rfl

theorem staticComplete (extra : Nat) (small : Static.bounded p n t = true) (yes : Linear p t) :
    Static.linear p (extra+n) t = true := by
  induction n generalizing t with
  | zero => simp [Static.bounded] at small
  | succ n ih =>
    rw [Nat.add_succ]
    cases t <;> simp only [Static.bounded] at small <;> try contradiction
    case Unit | Bool | Int =>
      rw [unfoldLinear] at yes
      simp [marked,key,peel] at yes
    case Struct i =>
      split at small <;> try contradiction
      rename_i d atI
      simp only [Static.linear,atI,Bool.or_eq_true,List.any_eq_true]
      exact ((record atI).mp yes).imp_right fun ⟨f,m,h⟩ => ⟨f,m,ih (List.all_eq_true.mp small f m) h⟩
    case Enum i =>
      split at small <;> try contradiction
      rename_i d atI
      simp only [Static.linear,atI,List.any_eq_true]
      simp only [List.all_eq_true] at small
      obtain ⟨ts,a,t,b,h⟩ := (variant atI).mp yes
      exact ⟨ts,a,t,b,ih (small ts a t b) h⟩
    case Refined i =>
      split at small <;> try contradiction
      rename_i d atI
      simp only [Static.linear,atI]
      exact ih small ((refinement atI).mp yes)
    all_goals
      simp only [Static.linear]
      exact ih small (carry yes rfl)

theorem agrees (small : Static.bounded p n t = true) :
    Static.linear p n t = check p t := by
  rw [Bool.eq_iff_iff,check_iff]
  exact ⟨staticFound,fun yes => by simpa using staticComplete 0 small yes⟩

#print axioms agrees
end Makoto.S1.ValidatorBridge.Linearity
