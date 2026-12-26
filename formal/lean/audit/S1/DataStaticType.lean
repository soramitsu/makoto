import DataFullRun
import DataFullRange

/-! Types of the fragment without evaluation fuel. `Has` is the value typing
    of `fits` for every depth. The two agree on types that unfold within the
    given depth, which the static checker requires of every local. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

deriving instance DecidableEq for Ty
deriving instance DecidableEq for Proj
deriving instance DecidableEq for Place

variable {p : Program} {h : Bool} {n m : Nat} {ty t : Ty} {v x : Value}

inductive Has (p : Program) (h : Bool) : Ty → Value → Prop where
  | gap {ty : Ty} (ok : h = true) : Has p h ty empty
  | unit : Has p h .Unit unit
  | bit {b : Bool} : Has p h .Bool (.node (.bit b) [])
  | number {t : IntTy} {n : Int} (ok : Data.inRange t n = true) : Has p h (.Int t) (.node (.number n t) [])
  | box {t : Ty} {i : Nat} {v : Value} (inner : Has p h t v) : Has p h (.Box t) (.node (.box i) [v])
  | array {t : Ty} {xs : List Value} (all : ∀ x ∈ xs, Has p h t x) :
      Has p h (.Array t xs.length) (.node .array xs)
  | slice {t : Ty} {xs : List Value} (len : xs.length < 2^64) (all : ∀ x ∈ xs, Has p h t x) :
      Has p h (.Slice t) (.node .array xs)
  | vec {t : Ty} {i : Option Nat} {c : Nat} {xs : List Value} (len : xs.length ≤ c ∧ c < 2^64) (all : ∀ x ∈ xs, Has p h t x) :
      Has p h (.Vec t) (.node (.vec i c) xs)
  | none {t : Ty} : Has p h (.Option t) (.node .none [])
  | some {t : Ty} {v : Value} (inner : Has p h t v) : Has p h (.Option t) (.node .some [v])
  | record {i : Nat} {d : StructDef} {xs : List Value} (found : p.types[i]? = some (.Struct d))
      (len : xs.length = d.fields.length)
      (all : ∀ (k : Nat) (x : Value) (f : FieldDef), xs[k]? = .some x → d.fields[k]? = .some f → Has p h f.ty x) :
      Has p h (.Struct i) (.node (.record i) xs)
  | variant {i k : Nat} {d : EnumDef} {xs : List Value} (found : p.types[i]? = some (.Enum d))
      (low : k < d.variants.length) (len : xs.length = ((d.payloads[k]?).getD []).length)
      (all : ∀ (j : Nat) (x : Value) (t : Ty), xs[j]? = .some x → ((d.payloads[k]?).getD [])[j]? = .some t → Has p h t x) :
      Has p h (.Enum i) (.node (.variant i k) xs)
  | refined {i : Nat} {d : RefineDef} {v : Value} (found : p.types[i]? = some (.Refine d))
      (inner : Has p h d.base v) : Has p h (.Refined i) v

/-- The type unfolds completely within `n` levels and stays in the fragment. -/
def bounded (p : Program) : Nat → Ty → Bool
  | 0,_ => false
  | _+1,.Unit | _+1,.Bool | _+1,.Int _ => true
  | n+1,.Box t | n+1,.Option t | n+1,.Array t _ | n+1,.Slice t | n+1,.Vec t => bounded p n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => d.fields.all fun f => bounded p n f.ty
    | _ => false
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => d.payloads.all fun ts => ts.all (bounded p n)
    | _ => false
  | n+1,.Refined i => match p.types[i]? with
    | some (.Refine d) => bounded p n d.base
    | _ => false
  | _+1,_ => false

theorem zipAll {α β : Type} {xs : List α} {ys : List β} {P : α × β → Bool} :
    (xs.zip ys).all P = true ↔ ∀ (k : Nat) x y, xs[k]? = some x → ys[k]? = some y → P (x,y) = true := by
  simp only [List.all_eq_true,List.mem_iff_getElem?,List.getElem?_zip_eq_some,Prod.forall]
  exact ⟨fun h k x y a b => h x y ⟨k,a,b⟩,fun h x y ⟨k,a,b⟩ => h k x y a b⟩

theorem fitsHas (ok : fits p h n ty v = true) : Has p h ty v := by
  induction n generalizing ty v with
  | zero => simp [fits] at ok
  | succ n ih =>
    unfold fits at ok
    split at ok <;> try contradiction
    case h_2 => exact .gap ok
    case h_3 => exact .unit
    case h_4 => exact .bit
    case h_5 =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,ok⟩ := ok
      exact .number ok
    case h_6 => cases ‹_ + 1 = _›; exact .box (ih ok)
    case h_7 =>
      cases ‹_ + 1 = _›
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
      obtain ⟨rfl,ok⟩ := ok
      exact .array fun x inside => ih (ok x inside)
    case h_8 =>
      cases ‹_ + 1 = _›
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      exact .slice ok.1 fun x inside => ih (ok.2 x inside)
    case h_9 =>
      cases ‹_ + 1 = _›
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      exact .vec ok.1 fun x inside => ih (ok.2 x inside)
    case h_10 => exact .none
    case h_11 => cases ‹_ + 1 = _›; exact .some (ih ok)
    case h_12 =>
      cases ‹_ + 1 = _›
      split at ok <;> try contradiction
      rename_i found
      simp only [Bool.and_eq_true,beq_iff_eq,zipAll] at ok
      obtain ⟨⟨rfl,len⟩,ok⟩ := ok
      exact .record found len fun k x f a b => ih (ok k x f a b)
    case h_13 =>
      cases ‹_ + 1 = _›
      split at ok <;> try contradiction
      rename_i found
      simp only [Bool.and_eq_true,beq_iff_eq,zipAll,decide_eq_true_eq] at ok
      obtain ⟨⟨rfl,low⟩,len,ok⟩ := ok
      exact .variant found low len fun k x f a b => ih (ok k x f a b)
    case h_14 =>
      cases ‹_ + 1 = _›
      split at ok <;> try contradiction
      rename_i found
      exact .refined found (ih ok)

theorem gapOnly (ok : Has p h ty v) (gap : v = empty) : h = true := by
  induction ok with
  | gap ok => exact ok
  | refined _ _ ih => exact ih gap
  | _ => cases gap

theorem hasFits (small : bounded p n ty = true) (ok : Has p h ty v) : fits p h n ty v = true := by
  induction n generalizing ty v with
  | zero => simp [bounded] at small
  | succ n ih =>
    cases ok with
    | gap ok => simp [fits,ok]
    | unit | bit | none => simp [fits]
    | number ok => simp [fits,ok]
    | box inner => simpa [fits] using ih (by simpa [bounded] using small) inner
    | some inner => simpa [fits] using ih (by simpa [bounded] using small) inner
    | array all =>
      simp only [fits,beq_self_eq_true,Bool.true_and,List.all_eq_true]
      exact fun x inside => ih (by simpa [bounded] using small) (all x inside)
    | slice len all =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      exact ⟨len,fun x inside => ih (by simpa [bounded] using small) (all x inside)⟩
    | vec len all =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      exact ⟨len,fun x inside => ih (by simpa [bounded] using small) (all x inside)⟩
    | record found len all =>
      simp only [bounded,found,List.all_eq_true] at small
      simp only [fits,found,beq_self_eq_true,Bool.true_and,len,zipAll]
      exact fun k x f a b => ih (small f (List.mem_of_getElem? b)) (all k x f a b)
    | variant found low len all =>
      simp only [bounded,found,List.all_eq_true] at small
      simp only [fits,found,beq_self_eq_true,Bool.true_and,len,zipAll,low,decide_true]
      intro k x f a b
      refine ih ?_ (all k x f a b)
      rename_i j d _
      cases row : d.payloads[j]? with
      | none => simp [row] at b
      | some ts =>
        simp only [row,Option.getD_some] at b
        exact small ts (List.mem_of_getElem? row) f (List.mem_of_getElem? b)
    | refined found inner =>
      simp only [bounded,found] at small
      have := ih small inner
      cases v with
      | node k xs =>
        unfold fits
        split <;> simp_all
        exact gapOnly inner rfl

/-- Only the local table can contain a proof-only slot. The type bound
    on parameters, return types and executable aggregates stays unchanged. -/
def boundSlot (p : Program) (d : LocalDecl) : Bool := bounded p 64 d.ty || ghostSlot d

theorem ghostEmpty {d : LocalDecl} (slot : ghostSlot d = true) (ok : Has p h d.ty v) :
    h = true ∧ v = empty := by
  unfold ghostSlot at slot
  split at slot <;> try contradiction
  rename_i _ eq
  rw [eq] at ok
  cases ok with
  | gap yes => exact ⟨yes,rfl⟩

theorem slotFits {d : LocalDecl} (small : boundSlot p d = true) (ok : Has p h d.ty v) :
    fits p h 64 d.ty v = true := by
  rcases Bool.or_eq_true_iff.mp small with plain | ghost
  · exact hasFits plain ok
  · obtain ⟨rfl,rfl⟩ := ghostEmpty ghost ok
    simp [fits]

/-- Refinement bases, followed at most `n` times. -/
def strip (p : Program) : Nat → Ty → Ty
  | n+1,.Refined i => match p.types[i]? with
    | some (.Refine d) => strip p n d.base
    | _ => .Refined i
  | _,t => t

theorem stripHas : Has p h (strip p n ty) v ↔ Has p h ty v := by
  induction n generalizing ty with
  | zero => simp [strip]
  | succ n ih =>
    unfold strip
    split <;> try exact Iff.rfl
    rename_i eq
    cases eq
    split <;> try exact Iff.rfl
    rename_i d found
    rw [ih]
    constructor
    · exact .refined found
    · intro ok
      cases ok with
      | gap ok => exact .gap ok
      | refined seen inner => rw [found] at seen; cases seen; exact inner

/-- No component owns a box. With `copy` every struct also has its Copy
    mark, and a slice is never Copy. Without it every struct lacks the linear mark. -/
def free (p : Program) (copy : Bool) : Nat → Ty → Bool
  | 0,_ => false
  | _+1,.Unit | _+1,.Bool | _+1,.Int _ => true
  | n+1,.Option t | n+1,.Array t _ => free p copy n t
  | n+1,.Slice t => !copy && free p copy n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => (if copy then d.copy else !d.linear) && d.fields.all fun f => free p copy n f.ty
    | _ => false
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => (!copy || decide (d.origin ≠ some .FnType)) &&
        d.payloads.all fun ts => ts.all (free p copy n)
    | _ => false
  | n+1,.Refined i => match p.types[i]? with
    | some (.Refine d) => free p copy n d.base
    | _ => false
  | _+1,_ => false

theorem ownersNil {k : Kind} {xs : List Value} :
    (Value.node k xs).owners = [] ↔ k.owns = [] ∧ ∀ x ∈ xs, x.owners = [] := by
  simp [Value.owners,List.flatMap_eq_nil_iff]

theorem freeOwners {copy : Bool} (none : free p copy n ty = true) (ok : Has p h ty v) : v.owners = [] := by
  induction n generalizing ty v with
  | zero => simp [free] at none
  | succ n ih =>
    cases ok with
    | gap => exact noHole
    | unit | bit | none | number => simp [ownersNil,Kind.owns]
    | box | vec => simp [free] at none
    | some inner => simpa [ownersNil,Kind.owns] using ih (by simpa [free] using none) inner
    | array all => simpa [ownersNil,Kind.owns] using fun x inside => ih (by simpa [free] using none) (all x inside)
    | slice _ all =>
      simp only [free,Bool.and_eq_true] at none
      simpa [ownersNil,Kind.owns] using fun x inside => ih none.2 (all x inside)
    | record found len all =>
      simp only [free,found,Bool.and_eq_true,List.all_eq_true] at none
      refine ownersNil.mpr ⟨rfl,fun x inside => ?_⟩
      obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp inside
      have lt : k < _ := (List.getElem?_eq_some_iff.mp here).choose
      rw [len] at lt
      exact ih (none.2 _ (List.getElem_mem lt)) (all k x _ here (List.getElem?_eq_getElem lt))
    | @variant _ j d xs found low len all =>
      simp only [free,found,Bool.and_eq_true,List.all_eq_true] at none
      refine ownersNil.mpr ⟨rfl,fun x inside => ?_⟩
      obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp inside
      have lt : k < _ := (List.getElem?_eq_some_iff.mp here).choose
      rw [len] at lt
      obtain ⟨t,there⟩ : ∃ t, ((d.payloads[j]?).getD [])[k]? = some t := ⟨_,List.getElem?_eq_getElem lt⟩
      refine ih ?_ (all k x t here there)
      clear all lt len
      cases row : d.payloads[j]? with
      | none => simp [row] at there
      | some ts =>
        simp only [row,Option.getD_some] at there
        exact none.2 ts (List.mem_of_getElem? row) _ (List.mem_of_getElem? there)
    | refined found inner =>
      simp only [free,found] at none
      exact ih none inner

/-- A vector owns its storage. -/
theorem freeVec {copy : Bool} {e : Ty} (none : free p copy n ty = true) : strip p m ty ≠ .Vec e := by
  induction m generalizing n ty with
  | zero => rintro rfl; cases n <;> simp [free] at none
  | succ m ih =>
    cases n with
    | zero => simp [free] at none
    | succ n =>
      cases ty <;> simp only [strip,ne_eq,reduceCtorEq,not_false_eq_true] <;> simp only [free,Bool.false_eq_true] at none
      split at none <;> try contradiction
      exact ih none

theorem liveNode {k : Kind} {xs : List Value} : (Value.node k xs).live = true ↔
    k ≠ .hole ∧ ∀ x ∈ xs, x.live = true := by
  simp [Value.live,Value.every,filled]

theorem hasLive (ok : Has p false ty v) : v.live = true := by
  induction ok with
  | gap ok => contradiction
  | unit | bit | none | number => simp [liveNode]
  | box _ ih | some _ ih => simpa [liveNode] using ih
  | array _ ih | slice _ _ ih | vec _ _ ih => exact liveNode.mpr ⟨by simp,ih⟩
  | record _ len _ ih | variant _ _ len _ ih =>
    refine liveNode.mpr ⟨by simp,fun x inside => ?_⟩
    obtain ⟨k,here⟩ := List.mem_iff_getElem?.mp inside
    have lt : k < _ := (List.getElem?_eq_some_iff.mp here).choose
    rw [len] at lt
    exact ih k x _ here (List.getElem?_eq_getElem lt)
  | refined _ _ ih => exact ih

theorem widen (ok : Has p false ty v) : Has p h ty v := by
  induction ok with
  | gap ok => contradiction
  | unit => exact .unit
  | bit => exact .bit
  | none => exact .none
  | number ok => exact .number ok
  | box _ ih => exact .box ih
  | some _ ih => exact .some ih
  | array _ ih => exact .array ih
  | slice len _ ih => exact .slice len ih
  | vec len _ ih => exact .vec len ih
  | record a b _ ih => exact .record a b ih
  | variant a b c _ ih => exact .variant a b c ih
  | refined a _ ih => exact .refined a ih

theorem complete (ok : Has p h ty v) (live : v.live = true) : Has p false ty v := by
  induction ok with
  | gap ok => simp [liveNode] at live
  | unit => exact .unit
  | bit => exact .bit
  | none => exact .none
  | number ok => exact .number ok
  | box _ ih => exact .box (ih ((liveNode.mp live).2 _ (by simp)))
  | some _ ih => exact .some (ih ((liveNode.mp live).2 _ (by simp)))
  | array _ ih => exact .array fun x inside => ih x inside ((liveNode.mp live).2 x inside)
  | slice len _ ih => exact .slice len fun x inside => ih x inside ((liveNode.mp live).2 x inside)
  | vec len _ ih => exact .vec len fun x inside => ih x inside ((liveNode.mp live).2 x inside)
  | record a b _ ih =>
    exact .record a b fun k x f u w => ih k x f u w ((liveNode.mp live).2 x (List.mem_of_getElem? u))
  | variant a b c _ ih =>
    exact .variant a b c fun k x f u w => ih k x f u w ((liveNode.mp live).2 x (List.mem_of_getElem? u))
  | refined a _ ih => exact .refined a (ih live)

#print axioms fitsHas
#print axioms hasFits
#print axioms stripHas
#print axioms freeOwners
#print axioms complete
end Makoto.S1.Raw.Full.Static
