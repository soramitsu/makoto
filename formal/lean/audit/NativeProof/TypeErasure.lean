import audit.NativeProof.CoreExec
import audit.NativeProof.RuntimeComparison

/-! Typed source data for the exact executable Core fragment. The lift keeps
constant tags and local/parameter declarations. A single structural erasure
produces the Core function executed in the matrix proof. -/
namespace NativeProof.TypeErasure
open CoreExec

inductive Ty where | flag | word | size | shift | array (n : Nat) | slice deriving DecidableEq
inductive Mode where | value | shared | mutable deriving DecidableEq
structure Sig where
  params : List (Mode × Ty)
  result : Ty
inductive TOp where
  | copy (id : Nat)
  | bool (b : Bool)
  | number (t : Ty) (n : Nat)
inductive TExpr where
  | use (o : TOp) | binary (b : Bin) (a c : TOp) | neg (a : TOp)
  | load (p : Place) | len (p : Place) | array (xs : List TOp) | repeat (a : TOp) (n : Nat)
inductive TArg where | value (o : TOp) | shared (id : Nat) | mutable (id : Nat)
inductive TStmt where
  | letv (dst : Nat) (v : TExpr) | assign (p : Place) (v : TOp)
  | bounds (dst : Nat) (i : TOp) (p : Place)
  | branch (cond : TOp) (yes no : List TStmt)
  | loop (head : List TStmt) (cond : TOp) (body : List TStmt)
  | call (dst callee : Nat) (args : List TArg) | ret (v : TOp)

structure TypedFn where
  locals : List Ty
  signature : Sig
  body : List TStmt

def TOp.erase : TOp → Operand
  | .copy id => .copy id | .bool b => .const (.flag b) | .number _ n => .const (.word n)
def TExpr.erase : TExpr → Expr
  | .use o => .use o.erase | .binary b x y => .binary b x.erase y.erase | .neg a => .neg a.erase
  | .load p => .load p | .len p => .len p | .array xs => .array (xs.map TOp.erase)
  | .repeat a n => .repeat a.erase n
def TArg.erase : TArg → Arg
  | .value a => .value a.erase | .shared id => .shared id | .mutable id => .mutable id
mutual
  def eraseBlock : List TStmt → List Stmt
    | [] => [] | s :: tail => eraseStmt s :: eraseBlock tail
  def eraseStmt : TStmt → Stmt
    | .letv d e => .letv d e.erase | .assign p v => .assign p v.erase
    | .bounds d i p => .bounds d i.erase p
    | .branch c a b => .branch c.erase (eraseBlock a) (eraseBlock b)
    | .loop h c b => .loop (eraseBlock h) c.erase (eraseBlock b)
    | .call d i a => .call d i (a.map TArg.erase) | .ret v => .ret v.erase
end

def TypedFn.erase (f : TypedFn) : Fn := ⟨f.locals.length, eraseBlock f.body⟩

def aggregate : Ty → Bool | .array _ | .slice => true | _ => false
def wordType : Ty → Bool | .word | .size => true | _ => false

def TOp.infer (ts : List Ty) : TOp → Option Ty
  | .copy id => ts[id]?
  | .bool _ => some .flag
  | .number t n => do
    let width ← match t with | .word | .size => some 64 | .shift => some 32 | _ => none
    guard (n < 2^width)
    return t

def placeType (ts : List Ty) (p : Place) : Option Ty := do
  let t ← ts[p.var]?
  match p.index with
  | none => return t
  | some i => guard (aggregate t && ts[i]? == some .size); return .word

def binaryType (op : Bin) (a b : Ty) : Option Ty := do
  match op with
  | .eq | .ne => guard (a == b); return .flag
  | .gt | .le | .lt => guard (wordType a && a == b); return .flag
  | .shr => guard (wordType a && b == .shift); return a
  | .add | .sub | .mul | .div | .mask => guard (wordType a && a == b); return a

def TExpr.infer (ts : List Ty) : TExpr → Option Ty
  | .use o => o.infer ts
  | .binary op x y => do binaryType op (← x.infer ts) (← y.infer ts)
  | .neg x => do guard ((← x.infer ts) == .flag); return .flag
  | .load p => placeType ts p
  | .len p => do guard (aggregate (← placeType ts p)); return .size
  | .array xs => do guard (xs.all fun x => x.infer ts == some .word); return .array xs.length
  | .repeat x n => do guard (x.infer ts == some .word); return .array n

def TArg.infer (ts : List Ty) : TArg → Option (Mode × Ty)
  | .value x => do return (.value, ← x.infer ts)
  | .shared i => do return (.shared, ← ts[i]?)
  | .mutable i => do return (.mutable, ← ts[i]?)

def writable (params : List (Mode × Ty)) (id : Nat) := !(params[id]?.any (fun p => p.1 == .shared))
def mutableAllowed (params : List (Mode × Ty)) : TArg → Bool
  | .mutable id => writable params id | _ => true

def matchesType (a b : Option Ty) : Bool := a.isSome && a == b
abbrev Signatures := Nat → Option Sig

mutual
  def checkBlock (ts : List Ty) (s : Sig) (fs : Signatures) : List TStmt → Bool
    | [] => true | x :: xs => checkStmt ts s fs x && checkBlock ts s fs xs
  def checkStmt (ts : List Ty) (s : Sig) (fs : Signatures) : TStmt → Bool
    | .letv d e => writable s.params d && matchesType ts[d]? (e.infer ts)
    | .assign p x => writable s.params p.var && matchesType (placeType ts p) (x.infer ts)
    | .bounds d i p => writable s.params d && ts[d]? == some .size && i.infer ts == some .size &&
        (placeType ts p).any aggregate
    | .branch c a b => c.infer ts == some .flag && checkBlock ts s fs a && checkBlock ts s fs b
    | .loop h c b => checkBlock ts s fs h && c.infer ts == some .flag && checkBlock ts s fs b
    | .call d id args => (fs id).any fun g => writable s.params d && ts[d]? == some g.result &&
        args.all (mutableAllowed s.params) && (args.mapM (TArg.infer ts)) == some g.params
    | .ret x => x.infer ts == some s.result
end

def TypedFn.valid (f : TypedFn) (fs : Signatures) : Bool :=
  f.locals.take f.signature.params.length == f.signature.params.map Prod.snd &&
  checkBlock f.locals f.signature fs f.body

/-- Acceptance of an equality node's type check implies it compares operands
with identical runtime tags; erasing u64 and usize cannot hide a cross-tag
equality. This is independent of how many operands the source DAG has. -/
theorem equality_tag (a b : Ty) (h : binaryType .eq a b = some .flag) : a = b := by
  by_cases same : a = b
  · exact same
  · have diff := beq_eq_false_iff_ne.mpr same
    simp [binaryType, guard, diff] at h
    contradiction

/-- A host runtime value retains the type tag erased by CoreExec. Array
length is part of a fixed-array type, while a slice can have any length. -/
inductive Value where
  | flag (b : Bool) | number (t : Ty) (n : Nat) | words (ns : List Nat)
  deriving DecidableEq

def Value.erase : Value → Val
  | .flag b => .flag b | .number _ n => .word n | .words ns => .words ns

def Fits : Value → Ty → Prop
  | .flag _, .flag => True
  | .number t n, k => t = k ∧ ((wordType k = true ∧ n < 2^64) ∨ (k = .shift ∧ n < 2^32))
  | .words ns, .array n => ns.length = n ∧ ∀ k ∈ ns, k < 2^64
  | .words ns, .slice => ∀ k ∈ ns, k < 2^64
  | _, _ => False

/-- This establishes equality reflection for all typed payloads and all
array lengths. Supplying two different tags would make the statement false. -/
theorem erased_equal_iff (t : Ty) (a b : Value) (ha : Fits a t) (hb : Fits b t) :
    a.erase = b.erase ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp_all [Value.erase, Fits]
  · rintro rfl; rfl

def TOp.typed (fr : Nat → Option Value) : TOp → Option Value
  | .copy i => fr i | .bool b => some (.flag b) | .number t n => some (.number t n)

def frameValue (fr : Frame) (i : Nat) : Option Val := do
  let v ← fr[i]?
  guard (v ≠ .unset)
  return v

/-- Copies and typed constants have the same outcome under erasure for
every frame related entry-by-entry, even when a local has not been set. -/
theorem operand_commutes (fr : Nat → Option Value) (core : Frame)
    (consistent : ∀ i, (fr i).map Value.erase = frameValue core i) (o : TOp) :
    (o.typed fr).map Value.erase = operand core o.erase := by
  cases o with
  | copy i => exact consistent i
  | bool _ | number _ _ => rfl

theorem operand_fits (ts : List Ty) (fr : Nat → Option Value)
    (consistent : ∀ i v t, fr i = some v → ts[i]? = some t → Fits v t)
    (o : TOp) (v : Value) (t : Ty) (hasTy : o.infer ts = some t) (read : o.typed fr = some v) :
    Fits v t := by
  cases o with
  | copy i => exact consistent i v t read hasTy
  | bool b => simp [TOp.infer, TOp.typed] at hasTy read; subst v; subst t; trivial
  | number k n =>
    simp [TOp.typed] at read; subst v
    cases k <;> simp [TOp.infer, guard] at hasTy
    all_goals split at hasTy
    all_goals first
      | change none = some t at hasTy; contradiction
      | simp at hasTy; subst t; simp_all [Fits, wordType]


/-- On any frame related by erasure, a well-typed equality or inequality
whose operands evaluate compares the same values as the erased evaluator.
The frame can contain arbitrary word payloads and arrays of any length. -/
theorem comparison_commutes (ts : List Ty) (fr : Nat → Option Value) (core : Frame)
    (sameFrame : ∀ i, (fr i).map Value.erase = frameValue core i)
    (typedFrame : ∀ i v t, fr i = some v → ts[i]? = some t → Fits v t)
    (neg : Bool) (p q : TOp) (x y : Value) (t u : Ty)
    (pt : p.infer ts = some t) (qt : q.infer ts = some u)
    (checked : binaryType (if neg then .ne else .eq) t u = some .flag)
    (px : p.typed fr = some x) (qy : q.typed fr = some y) :
    expr core (TExpr.binary (if neg then .ne else .eq) p q).erase =
      some (.flag (RuntimeWord.equalValue neg (x == y))) := by
  have same : t = u := by
    apply equality_tag t u
    cases neg <;> exact checked
  subst u
  have eqv := erased_equal_iff t x y (operand_fits ts fr typedFrame p x t pt px)
    (operand_fits ts fr typedFrame q y t qt qy)
  have xy : (x.erase == y.erase) = (x == y) := by
    by_cases h : x = y
    · subst y; simp
    · rw [beq_eq_false_iff_ne.mpr (mt eqv.mp h), beq_eq_false_iff_ne.mpr h]
  have left := (operand_commutes fr core sameFrame p).symm
  have right := (operand_commutes fr core sameFrame q).symm
  simp only [px, Option.map_some] at left
  simp only [qy, Option.map_some] at right
  cases neg
  · change (operand core p.erase >>= fun a => operand core q.erase >>= fun b => binary .eq a b) = _
    rw [left, right]
    exact congrArg (fun b => some (Val.flag b)) xy
  · change (operand core p.erase >>= fun a => operand core q.erase >>= fun b => binary .ne a b) = _
    rw [left, right]
    exact congrArg (fun b => some (Val.flag (!b))) xy

end NativeProof.TypeErasure
