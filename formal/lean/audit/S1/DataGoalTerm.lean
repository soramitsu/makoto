import DataGoalWide

/-! Logical values, and the terms in which obligations are written. A logical
    value has no box and no hole. The meaning of a term follows
    formal/lean/Makoto/Prelude.lean on one untyped universe. A goal quantifies
    over the values of the carriers of its binders. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

inductive Label where
  | unit | bool (b : Bool) | int (n : Int) | list | none | some | record | variant (k : Nat)
  deriving DecidableEq

inductive Image where
  | node (label : Label) (children : List Image)

namespace Image
abbrev unit := node .unit []
abbrev bool (b : Bool) := node (.bool b) []
abbrev int (n : Int) := node (.int n) []

def children : Image → List Image | node _ xs => xs
def num : Image → Int | node (.int n) _ => n | _ => 0
def yes (d : Image) : Prop := d = .bool true
def tag : Image → Nat | node (.variant k) _ => k | _ => 0
end Image

/-- What a label of the store says about the logical value. A box and a hole
    have no label of their own. -/
def label : Kind → Option Label
  | .hole | .box _ => none
  | .unit => some .unit
  | .bit b => some (.bool b)
  | .number n _ => some (.int n)
  | .record _ => some .record
  | .array | .vec .. => some .list
  | .none => some .none
  | .some => some .some
  | .variant _ k => some (.variant k)

/-- A stored value agrees with a logical one. Boxes are skipped and a hole
    agrees with everything. -/
inductive Sees : Image → Value → Prop where
  | gap {d : Image} : Sees d empty
  | box {d : Image} {i : Nat} {v : Value} (inner : Sees d v) : Sees d (.node (.box i) [v])
  | node {l : Label} {k : Kind} {ds : List Image} {vs : List Value} (same : label k = some l)
      (len : ds.length = vs.length)
      (all : ∀ (i : Nat) d v, ds[i]? = some d → vs[i]? = some v → Sees d v) : Sees (.node l ds) (.node k vs)

/-- The logical value of a complete stored value. -/
def image : Value → Image
  | .node (.box _) [v] => image v
  | .node k xs => .node ((label k).getD .unit) (xs.map image)

/-- The logical values of a type. With `strict` they satisfy its range and
    length conditions, otherwise they only have its carrier. -/
inductive Fit (p : Program) (strict : Bool) : Ty → Image → Prop where
  | unit : Fit p strict .Unit .unit
  | bool {b : Bool} : Fit p strict .Bool (.bool b)
  | int {t : IntTy} {n : Int} (ok : strict = true → Data.inRange t n = true) : Fit p strict (.Int t) (.int n)
  | math {n : Int} : Fit p strict .MathInt (.int n)
  | box {t : Ty} {d : Image} (inner : Fit p strict t d) : Fit p strict (.Box t) d
  | list {t : Ty} {n : Nat} {xs : List Image} (len : strict = true → xs.length = n)
      (all : ∀ x ∈ xs, Fit p strict t x) : Fit p strict (.Array t n) (.node .list xs)
  | slice {t : Ty} {xs : List Image} (len : strict = true → xs.length ≤ most p t)
      (all : ∀ x ∈ xs, Fit p strict t x) : Fit p strict (.Slice t) (.node .list xs)
  | none {t : Ty} : Fit p strict (.Option t) (.node .none [])
  | some {t : Ty} {d : Image} (inner : Fit p strict t d) : Fit p strict (.Option t) (.node .some [d])
  | record {i : Nat} {d : StructDef} {xs : List Image} (found : p.types[i]? = some (.Struct d))
      (len : xs.length = d.fields.length)
      (all : ∀ (k : Nat) (x : Image) (f : FieldDef), xs[k]? = .some x → d.fields[k]? = .some f → Fit p strict f.ty x) :
      Fit p strict (.Struct i) (.node .record xs)
  | variant {i k : Nat} {d : EnumDef} {xs : List Image} (found : p.types[i]? = some (.Enum d))
      (low : k < d.variants.length) (len : xs.length = ((d.payloads[k]?).getD []).length)
      (all : ∀ (j : Nat) (x : Image) (t : Ty), xs[j]? = .some x → ((d.payloads[k]?).getD [])[j]? = .some t →
        Fit p strict t x) :
      Fit p strict (.Enum i) (.node (.variant k) xs)

/-- The default of a carrier, for every type that unfolds within the depth. -/
def zero (p : Program) : Nat → Ty → Option Image
  | 0,_ => none
  | _+1,.Unit => some .unit
  | _+1,.Bool => some (.bool false)
  | _+1,.Int _ | _+1,.MathInt => some (.int 0)
  | _+1,.Array _ _ | _+1,.Slice _ => some (.node .list [])
  | _+1,.Option _ => some (.node .none [])
  | n+1,.Box t => zero p n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => (d.fields.mapM fun f => zero p n f.ty).map (.node .record)
    | _ => none
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => if d.variants.length = 0 then none else
        (((d.payloads[0]?).getD []).mapM (zero p n)).map (.node (.variant 0))
    | _ => none
  | _+1,_ => none

/-- A binder of a goal, or a variable bound inside a formula. -/
inductive Name where
  | free (id : Nat) (ty : Ty)
  | bound (id : Nat)
  deriving DecidableEq

inductive Op where
  | add | sub | mul | div | mod | tdiv | tmod | band | bor | bxor
  | eq | ne | lt | le | gt | ge | and | or | imp | iff
  deriving DecidableEq

/-- Data terms and formulas in one syntax, as in `ukehi::term`. -/
inductive Term where
  | var (x : Name)
  | int (n : Int)
  | prop (b : Bool)
  /-- A literal of the type. Its parts are a chain of `cons` and `nil`. -/
  | node (ty : Ty) (l : Label) (parts : Term)
  | nil
  | cons (a rest : Term)
  | bin (op : Op) (a b : Term)
  /-- The bitwise functions of the prelude at a width. -/
  | word (op : Op) (w : Nat) (sg : Bool) (a b : Term)
  | not (a : Term)
  | neg (a : Term)
  | bnot (a : Term)
  /-- `decide` of a comparison, or the classical decision of a formula. -/
  | test (classical : Bool) (a : Term)
  | pow (a : Term)
  | ite (c a b : Term)
  | all (x : Nat) (ty : Ty) (a : Term)
  | any (x : Nat) (ty : Ty) (a : Term)
  | len (a : Term)
  | get (ty : Ty) (a i : Term)
  | set (back : Bool) (a i v : Term)
  | fill (n : Nat) (a : Term)
  | field (ty i : Nat) (a : Term)
  | update (ty i : Nat) (a v : Term)
  | isSome (a : Term)
  | tag (ty : Nat) (a : Term)
  /-- Payload field `i` of variant `k`. For `Option` this is `getD`. -/
  | payload (ty : Ty) (k i : Nat) (a : Term)
  /-- Specification function `i`. Its arguments are a chain. -/
  | app (i : Nat) (args : Term)
  /-- `Makoto.Seq.subrange`. -/
  | part (a lo hi : Term)
  /-- Read a shared range using the signed difference in Makoto.V2.list_slice. -/
  | loan (a lo hi : Term)
  /-- Replace a half-open range as in Makoto.V2.list_splice. -/
  | splice (a lo hi written : Term)
  /-- An arm of a `match` on `s` and the arms after it. The arm is for variant
      `k`, or a wildcard, and `x` stands for the payload in `a`. -/
  | pick (ty : Ty) (k x : Option Nat) (s a rest : Term)
  deriving DecidableEq

abbrev Term.yes : Term := .node .Bool (.bool true) .nil
abbrev Term.no : Term := .node .Bool (.bool false) .nil

abbrev Valuation := Name → Image

def Valuation.with (ρ : Valuation) (x : Name) (d : Image) : Valuation := fun y => if y = x then d else ρ y

/-- What the specification functions of a package mean: the value for each list
    of arguments, or the truth if the result is a `Bool`. The theorems hold for
    every choice. -/
class Meaning where
  value : Nat → List Image → Image
  truth : Nat → List Image → Prop

variable [Meaning]

/-- Integer meaning of the infix operators, with the definitions of Lean. -/
def numeric (op : Op) (a b : Int) : Int :=
  match op with
  | .add => a+b | .sub => a-b | .mul => a*b | .div => a/b | .mod => a%b
  | .tdiv => a.tdiv b | .tmod => a.tmod b | _ => 0

/-- `Makoto.band`, `Makoto.bor` and `Makoto.bxor`. -/
def bitwise (op : Op) (w : Nat) (sg : Bool) (a b : Int) : Int :=
  match op with
  | .band => value sg (BitVec.ofInt w a &&& BitVec.ofInt w b)
  | .bor => value sg (BitVec.ofInt w a ||| BitVec.ofInt w b)
  | .bxor => value sg (BitVec.ofInt w a ^^^ BitVec.ofInt w b)
  | _ => 0

def compared (op : Op) (a b : Int) : Prop :=
  match op with
  | .lt => a < b | .le => a ≤ b | .gt => a > b | .ge => a ≥ b | _ => False

open Classical in
noncomputable def judged (P : Prop) : Image := .bool (decide P)

/-- `Makoto.Seq.get`, and `Makoto.Seq.update` or `Makoto.V2.list_set`. -/
def nth (d : Image) (xs : List Image) (i : Int) : Image := if 0 ≤ i then (xs[i.toNat]?).getD d else d
def replace (xs : List Image) (i : Int) (v : Image) : List Image := if 0 ≤ i then xs.set i.toNat v else xs

/-- `Makoto.Seq.subrange`. -/
def slice (xs : List Image) (a b : Int) : List Image := (xs.drop a.toNat).take (b.toNat - a.toNat)

/-- The variant index of a value of an enum or `Option` type. -/
def tagged (ty : Ty) (d : Image) : Nat :=
  match ty with
  | .Option _ => match d with | .node .some _ => 1 | _ => 0
  | _ => d.tag

def chosen (d : Image) (k i : Nat) : Image → Image
  | .node (.variant j) xs => if j = k then (xs[i]?).getD d else d
  | .node .some xs => (xs[i]?).getD d
  | _ => d

section
variable (p : Program)

def default (ty : Ty) : Image := (zero p 64 ty).getD .unit

/-- The declared type of a payload field. -/
def payloadType (ty : Ty) (k i : Nat) : Ty := (((Static.payload p ty k).getD [])[i]?).getD .Unit

/-- The payload field `i` of variant `k` in a value. -/
def inside (ty : Ty) (k i : Nat) (d : Image) : Image := chosen (default p (payloadType p ty k i)) k i d

/-- The payload under the name that an arm gives it. -/
def Valuation.opened (ρ : Valuation) (ty : Ty) (x : Option Nat) (d : Image) : Valuation :=
  match x with | none => ρ | some x => ρ.with (.bound x) (inside p ty 1 0 d)

open Classical in
/-- The value of a data term and the truth of a formula. -/
noncomputable def Term.sem (t : Term) (ρ : Valuation) : Image × Prop :=
  match t with
  | .var x => (ρ x,False)
  | .int n => (.int n,False)
  | .prop b => (.unit,b = true)
  | .node _ l xs => (.node l (xs.sem ρ).1.children,False)
  | .nil => (.node .list [],False)
  | .cons a xs => (.node .list ((a.sem ρ).1 :: (xs.sem ρ).1.children),False)
  | .bin op a b =>
    let x := a.sem ρ
    let y := b.sem ρ
    (.int (numeric op x.1.num y.1.num),
      match op with
      | .eq => x.1 = y.1
      | .ne => x.1 ≠ y.1
      | .and => x.2 ∧ y.2
      | .or => x.2 ∨ y.2
      | .imp => x.2 → y.2
      | .iff => x.2 ↔ y.2
      | op => compared op x.1.num y.1.num)
  | .word op w sg a b => (.int (bitwise op w sg (a.sem ρ).1.num (b.sem ρ).1.num),False)
  | .not a => (.unit,¬(a.sem ρ).2)
  | .neg a => (.int (-(a.sem ρ).1.num),False)
  | .bnot a => (judged ¬(a.sem ρ).1.yes,False)
  | .test _ a => (judged (a.sem ρ).2,False)
  | .pow a => (.int (2^(a.sem ρ).1.num.toNat),False)
  | .ite c a b => (if (c.sem ρ).2 then (a.sem ρ).1 else (b.sem ρ).1,False)
  | .all x ty a => (.unit,∀ d, Fit p false ty d → (a.sem (ρ.with (.bound x) d)).2)
  | .any x ty a => (.unit,∃ d, Fit p false ty d ∧ (a.sem (ρ.with (.bound x) d)).2)
  | .len a => (.int (a.sem ρ).1.children.length,False)
  | .get ty a i => (nth (default p ty) (a.sem ρ).1.children (i.sem ρ).1.num,False)
  | .set _ a i v => (.node .list (replace (a.sem ρ).1.children (i.sem ρ).1.num (v.sem ρ).1),False)
  | .fill n a => (.node .list (List.replicate n (a.sem ρ).1),False)
  | .field _ i a => (((a.sem ρ).1.children[i]?).getD .unit,False)
  | .update _ i a v => (.node .record ((a.sem ρ).1.children.set i (v.sem ρ).1),False)
  | .isSome a => (.bool (match (a.sem ρ).1 with | .node .some _ => true | _ => false),False)
  | .tag _ a => (.int (a.sem ρ).1.tag,False)
  | .payload ty k i a => (chosen (default p (payloadType p ty k i)) k i (a.sem ρ).1,False)
  | .app i xs => (Meaning.value i (xs.sem ρ).1.children,Meaning.truth i (xs.sem ρ).1.children)
  | .part a i j => (.node .list (slice (a.sem ρ).1.children (i.sem ρ).1.num (j.sem ρ).1.num),False)
  | .loan a i j =>
    (.node .list (((a.sem ρ).1.children.drop (i.sem ρ).1.num.toNat).take
      ((j.sem ρ).1.num - (i.sem ρ).1.num).toNat),False)
  | .splice a i j b =>
    (.node .list ((a.sem ρ).1.children.take (i.sem ρ).1.num.toNat ++
      (b.sem ρ).1.children ++ (a.sem ρ).1.children.drop (j.sem ρ).1.num.toNat),False)
  | .pick ty k x s a rest => if k.all (tagged ty (s.sem ρ).1 == ·) then a.sem (ρ.opened p ty x (s.sem ρ).1) else rest.sem ρ

noncomputable def Term.val (t : Term) (ρ : Valuation) : Image := (t.sem p ρ).1
def Term.holds (t : Term) (ρ : Valuation) : Prop := (t.sem p ρ).2

section
variable {p} {ρ : Valuation} {a b c v i : Term} {n : Int} {k : Nat} {l : Label} {ty : Ty} {op : Op} {q : Bool}
omit [Meaning] in
@[simp] theorem Image.childrenNode {xs : List Image} : (Image.node l xs).children = xs := rfl
omit [Meaning] in
@[simp] theorem Image.numInt : (Image.int n).num = n := rfl
@[simp] theorem Term.valVar {x : Name} : (Term.var x).val p ρ = ρ x := rfl
@[simp] theorem Term.valInt : (Term.int n).val p ρ = .int n := rfl
@[simp] theorem Term.valNode : (Term.node ty l a).val p ρ = .node l (a.val p ρ).children := rfl
@[simp] theorem Term.valNil : Term.nil.val p ρ = .node .list [] := rfl
@[simp] theorem Term.valCons : (Term.cons a b).val p ρ = .node .list (a.val p ρ :: (b.val p ρ).children) := rfl
@[simp] theorem Term.valBin : (Term.bin op a b).val p ρ = .int (numeric op (a.val p ρ).num (b.val p ρ).num) := rfl
@[simp] theorem Term.valWord : (Term.word op k q a b).val p ρ =
    .int (bitwise op k q (a.val p ρ).num (b.val p ρ).num) := rfl
@[simp] theorem Term.valNeg : (Term.neg a).val p ρ = .int (-(a.val p ρ).num) := rfl
@[simp] theorem Term.valBnot : (Term.bnot a).val p ρ = judged ¬(a.val p ρ).yes := rfl
@[simp] theorem Term.valTest : (Term.test q a).val p ρ = judged (a.holds p ρ) := rfl
@[simp] theorem Term.valPow : (Term.pow a).val p ρ = .int (2^(a.val p ρ).num.toNat) := rfl
open Classical in
theorem Term.valIte : (Term.ite c a b).val p ρ = if c.holds p ρ then a.val p ρ else b.val p ρ := rfl
@[simp] theorem Term.valLen : (Term.len a).val p ρ = .int (a.val p ρ).children.length := rfl
@[simp] theorem Term.valGet : (Term.get ty a b).val p ρ =
    nth (default p ty) (a.val p ρ).children (b.val p ρ).num := rfl
@[simp] theorem Term.valSet : (Term.set q a b c).val p ρ =
    .node .list (replace (a.val p ρ).children (b.val p ρ).num (c.val p ρ)) := rfl
@[simp] theorem Term.valFill : (Term.fill k a).val p ρ = .node .list (List.replicate k (a.val p ρ)) := rfl
@[simp] theorem Term.valField {i j : Nat} : (Term.field i j a).val p ρ = ((a.val p ρ).children[j]?).getD .unit := rfl
@[simp] theorem Term.valUpdate {i j : Nat} : (Term.update i j a b).val p ρ =
    .node .record ((a.val p ρ).children.set j (b.val p ρ)) := rfl
@[simp] theorem Term.valTag {i : Nat} : (Term.tag i a).val p ρ = .int (a.val p ρ).tag := rfl
@[simp] theorem Term.valPayload {j i : Nat} : (Term.payload ty j i a).val p ρ =
    chosen (default p (payloadType p ty j i)) j i (a.val p ρ) := rfl
theorem Term.valApp {i : Nat} : (Term.app i a).val p ρ = Meaning.value i (a.val p ρ).children := rfl
theorem Term.holdsApp {i : Nat} : (Term.app i a).holds p ρ = Meaning.truth i (a.val p ρ).children := rfl
@[simp] theorem Term.valPart : (Term.part a b c).val p ρ =
    .node .list (slice (a.val p ρ).children (b.val p ρ).num (c.val p ρ).num) := rfl
@[simp] theorem Term.valLoan : (Term.loan a b c).val p ρ =
    .node .list (((a.val p ρ).children.drop (b.val p ρ).num.toNat).take
      ((c.val p ρ).num - (b.val p ρ).num).toNat) := rfl
@[simp] theorem Term.valSplice {w : Term} : (Term.splice a b c w).val p ρ =
    .node .list ((a.val p ρ).children.take (b.val p ρ).num.toNat ++ (w.val p ρ).children ++
      (a.val p ρ).children.drop (c.val p ρ).num.toNat) := rfl
theorem Term.valPick {j x : Option Nat} : (Term.pick ty j x a b c).val p ρ =
    if j.all (tagged ty (a.val p ρ) == ·) then b.val p (ρ.opened p ty x (a.val p ρ)) else c.val p ρ := by
  unfold Term.val; rw [Term.sem]; split <;> rfl
theorem Term.holdsPick {j x : Option Nat} : (Term.pick ty j x a b c).holds p ρ =
    if j.all (tagged ty (a.val p ρ) == ·) then b.holds p (ρ.opened p ty x (a.val p ρ)) else c.holds p ρ := by
  unfold Term.holds Term.val; rw [Term.sem]; split <;> rfl
theorem Term.valIsSome : (Term.isSome a).val p ρ = .bool (match a.val p ρ with | .node .some _ => true | _ => false) := rfl
@[simp] theorem Term.holdsAll {x : Nat} : (Term.all x ty a).holds p ρ =
    ∀ d, Fit p false ty d → a.holds p (ρ.with (.bound x) d) := rfl
@[simp] theorem Term.holdsAny {x : Nat} : (Term.any x ty a).holds p ρ =
    ∃ d, Fit p false ty d ∧ a.holds p (ρ.with (.bound x) d) := rfl
@[simp] theorem Term.holdsProp : (Term.prop q).holds p ρ = (q = true) := rfl
@[simp] theorem Term.holdsEq : (Term.bin .eq a b).holds p ρ = (a.val p ρ = b.val p ρ) := rfl
@[simp] theorem Term.holdsNe : (Term.bin .ne a b).holds p ρ = (a.val p ρ ≠ b.val p ρ) := rfl
@[simp] theorem Term.holdsAnd : (Term.bin .and a b).holds p ρ = (a.holds p ρ ∧ b.holds p ρ) := rfl
@[simp] theorem Term.holdsOr : (Term.bin .or a b).holds p ρ = (a.holds p ρ ∨ b.holds p ρ) := rfl
@[simp] theorem Term.holdsImp : (Term.bin .imp a b).holds p ρ = (a.holds p ρ → b.holds p ρ) := rfl
@[simp] theorem Term.holdsIff : (Term.bin .iff a b).holds p ρ = (a.holds p ρ ↔ b.holds p ρ) := rfl
@[simp] theorem Term.holdsLt : (Term.bin .lt a b).holds p ρ = ((a.val p ρ).num < (b.val p ρ).num) := rfl
@[simp] theorem Term.holdsLe : (Term.bin .le a b).holds p ρ = ((a.val p ρ).num ≤ (b.val p ρ).num) := rfl
@[simp] theorem Term.holdsGt : (Term.bin .gt a b).holds p ρ = ((a.val p ρ).num > (b.val p ρ).num) := rfl
@[simp] theorem Term.holdsGe : (Term.bin .ge a b).holds p ρ = ((a.val p ρ).num ≥ (b.val p ρ).num) := rfl
@[simp] theorem Term.holdsNot : (Term.not a).holds p ρ = ¬a.holds p ρ := rfl
omit [Meaning] in
theorem judgedYes {P : Prop} : (judged P).yes ↔ P := by simp [judged,Image.yes]
end
end

/-- Every free variable was allocated before `n`. -/
def Term.low (n : Nat) : Term → Bool
  | .var (.free i _) => decide (i < n)
  | .var (.bound _) | .int _ | .prop _ | .nil => true
  | .node _ _ a | .not a | .neg a | .bnot a | .test _ a | .pow a | .all _ _ a | .any _ _ a | .len a | .fill _ a
  | .field _ _ a | .isSome a | .tag _ a | .payload _ _ _ a | .app _ a => a.low n
  | .cons a b | .bin _ a b | .word _ _ _ a b | .get _ a b | .update _ _ a b => a.low n && b.low n
  | .ite a b c | .set _ a b c | .part a b c | .loan a b c | .pick _ _ _ a b c => a.low n && b.low n && c.low n
  | .splice a b c d => a.low n && b.low n && c.low n && d.low n

/-- The free variables. -/
def Term.free : Term → List Name
  | .var (.free i ty) => [.free i ty]
  | .var (.bound _) | .int _ | .prop _ | .nil => []
  | .node _ _ a | .not a | .neg a | .bnot a | .test _ a | .pow a | .all _ _ a | .any _ _ a | .len a | .fill _ a
  | .field _ _ a | .isSome a | .tag _ a | .payload _ _ _ a | .app _ a => a.free
  | .cons a b | .bin _ a b | .word _ _ _ a b | .get _ a b | .update _ _ a b => a.free ++ b.free
  | .ite a b c | .set _ a b c | .part a b c | .loan a b c | .pick _ _ _ a b c => a.free ++ b.free ++ c.free
  | .splice a b c d => a.free ++ b.free ++ c.free ++ d.free

/-- The two valuations agree below `n` and on bound variables. -/
def Agree (n : Nat) (ρ σ : Valuation) : Prop :=
  (∀ i ty, i < n → ρ (.free i ty) = σ (.free i ty)) ∧ ∀ x, ρ (.bound x) = σ (.bound x)

variable {p : Program} {n m : Nat} {ρ σ τ : Valuation}

theorem Agree.refl : Agree n ρ ρ := ⟨fun _ _ _ => rfl,fun _ => rfl⟩
theorem Agree.symm (h : Agree n ρ σ) : Agree n σ ρ := ⟨fun i t lt => (h.1 i t lt).symm,fun x => (h.2 x).symm⟩
theorem Agree.trans (h : Agree n ρ σ) (g : Agree n σ τ) : Agree n ρ τ :=
  ⟨fun i t lt => (h.1 i t lt).trans (g.1 i t lt),fun x => (h.2 x).trans (g.2 x)⟩
theorem Agree.less (h : Agree n ρ σ) (le : m ≤ n) : Agree m ρ σ := ⟨fun i t lt => h.1 i t (by omega),h.2⟩

theorem Agree.fresh {i : Nat} {ty : Ty} {d : Image} (h : Agree n ρ σ) (le : n ≤ i) :
    Agree n ρ (σ.with (.free i ty) d) := by
  refine ⟨fun j t lt => ?_,fun x => by simpa [Valuation.with] using h.2 x⟩
  have : (Name.free j t) ≠ .free i ty := by intro eq; cases eq; omega
  simpa [Valuation.with,this] using h.1 j t lt

theorem Agree.under {x : Nat} {d : Image} (h : Agree n ρ σ) :
    Agree n (ρ.with (.bound x) d) (σ.with (.bound x) d) := by
  refine ⟨fun j t lt => by simpa [Valuation.with] using h.1 j t lt,fun y => ?_⟩
  simp only [Valuation.with]
  split
  · rfl
  · exact h.2 y

/-- A term has one meaning under valuations that agree on its variables. -/
theorem Term.stable {t : Term} (old : t.low n = true) (h : Agree n ρ σ) : t.sem p ρ = t.sem p σ := by
  induction t generalizing ρ σ with
  | var x =>
    cases x with
    | free i ty => simp only [Term.sem,h.1 i ty (by simpa [Term.low] using old)]
    | bound x => simp only [Term.sem,h.2 x]
  | int | prop | nil => rfl
  | all x ty a ih | any x ty a ih =>
    simp only [Term.low] at old
    simp only [Term.sem]
    have : ∀ d, a.sem p (ρ.with (.bound x) d) = a.sem p (σ.with (.bound x) d) := fun d => ih old h.under
    simp only [this]
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih | app _ a ih =>
    simp only [Term.low] at old
    simp only [Term.sem,ih old h]
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [Term.low,Bool.and_eq_true] at old
    simp only [Term.sem,ia old.1 h,ib old.2 h]
  | ite a b c ia ib ic | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic =>
    simp only [Term.low,Bool.and_eq_true] at old
    simp only [Term.sem]
    rw [ia old.1.1 h,ib old.1.2 h,ic old.2 h]
  | splice a b c d ia ib ic id =>
    simp only [Term.low,Bool.and_eq_true] at old
    simp only [Term.sem,ia old.1.1.1 h,ib old.1.1.2 h,ic old.1.2 h,id old.2 h]
  | pick ty k x s a rest is ia ir =>
    simp only [Term.low,Bool.and_eq_true] at old
    simp only [Term.sem,is old.1.1 h,ir old.2 h]
    have : ∀ d, a.sem p (ρ.opened p ty x d) = a.sem p (σ.opened p ty x d) := fun d => by
      cases x with
      | none => exact ia old.1.2 h
      | some x => exact ia old.1.2 h.under
    rw [this]

theorem Term.sameVal {t : Term} (old : t.low n = true) (h : Agree n ρ σ) : t.val p ρ = t.val p σ :=
  congrArg Prod.fst (stable old h)
theorem Term.sameHolds {t : Term} (old : t.low n = true) (h : Agree n ρ σ) : t.holds p ρ ↔ t.holds p σ :=
  iff_of_eq (congrArg Prod.snd (stable old h))

/-- Every bound variable of the term, also under its own binder, is in `P`. -/
def Term.only (P : Nat → Bool) : Term → Bool
  | .var (.bound x) => P x
  | .var (.free ..) | .int _ | .prop _ | .nil => true
  | .node _ _ a | .not a | .neg a | .bnot a | .test _ a | .pow a | .all _ _ a | .any _ _ a | .len a | .fill _ a
  | .field _ _ a | .isSome a | .tag _ a | .payload _ _ _ a | .app _ a => a.only P
  | .cons a b | .bin _ a b | .word _ _ _ a b | .get _ a b | .update _ _ a b => a.only P && b.only P
  | .ite a b c | .set _ a b c | .part a b c | .loan a b c | .pick _ _ _ a b c => a.only P && b.only P && c.only P
  | .splice a b c d => a.only P && b.only P && c.only P && d.only P

/-- The variable `x` does not occur. -/
abbrev Term.skips (x : Nat) : Term → Bool := Term.only (· != x)

theorem Term.steady {P : Nat → Bool} {t : Term} (names : t.only P = true) (free : ∀ i ty, ρ (.free i ty) = σ (.free i ty))
    (bound : ∀ x, P x = true → ρ (.bound x) = σ (.bound x)) : t.sem p ρ = t.sem p σ := by
  induction t generalizing ρ σ with
  | var x =>
    cases x with
    | free i ty => simp only [Term.sem,free i ty]
    | bound x => simp only [Term.sem,bound x (by simpa [Term.only] using names)]
  | int | prop | nil => rfl
  | all x ty a ih | any x ty a ih =>
    simp only [Term.only] at names
    simp only [Term.sem]
    have : ∀ d, a.sem p (ρ.with (.bound x) d) = a.sem p (σ.with (.bound x) d) := fun d =>
      ih names (fun i t => by simpa [Valuation.with] using free i t) (fun y good => by
        simp only [Valuation.with]
        split
        · rfl
        · exact bound y good)
    simp only [this]
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih | app _ a ih =>
    simp only [Term.only] at names
    simp only [Term.sem,ih names free bound]
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [Term.only,Bool.and_eq_true] at names
    simp only [Term.sem,ia names.1 free bound,ib names.2 free bound]
  | ite a b c ia ib ic | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic =>
    simp only [Term.only,Bool.and_eq_true] at names
    simp only [Term.sem]
    rw [ia names.1.1 free bound,ib names.1.2 free bound,ic names.2 free bound]
  | splice a b c d ia ib ic id =>
    simp only [Term.only,Bool.and_eq_true] at names
    simp only [Term.sem,ia names.1.1.1 free bound,ib names.1.1.2 free bound,
      ic names.1.2 free bound,id names.2 free bound]
  | pick ty k x s a rest is ia ir =>
    simp only [Term.only,Bool.and_eq_true] at names
    simp only [Term.sem,is names.1.1 free bound,ir names.2 free bound]
    have : ∀ d, a.sem p (ρ.opened p ty x d) = a.sem p (σ.opened p ty x d) := fun d => by
      cases x with
      | none => exact ia names.1.2 free bound
      | some x => exact ia names.1.2 (fun i t => by simpa [Valuation.opened,Valuation.with] using free i t) (fun y good => by
          simp only [Valuation.opened,Valuation.with]
          split
          · rfl
          · exact bound y good)
    rw [this]

theorem Term.apart {P : Nat → Bool} {t : Term} {x : Nat} {d : Image} (names : t.only P = true) (out : P x = false) :
    t.sem p (ρ.with (.bound x) d) = t.sem p ρ :=
  steady names (fun i ty => by simp [Valuation.with]) fun y good => by
    have : (Name.bound y) ≠ .bound x := by rintro eq; cases eq; rw [good] at out; contradiction
    simp [Valuation.with,this]

theorem Term.apartVal {P : Nat → Bool} {t : Term} {x : Nat} {d : Image} (names : t.only P = true) (out : P x = false) :
    t.val p (ρ.with (.bound x) d) = t.val p ρ := congrArg Prod.fst (apart names out)

#print axioms Term.stable
#print axioms Term.steady
end Makoto.S1.Raw.Full.Goal
