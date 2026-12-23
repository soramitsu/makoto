import audit.NativeProof.LayoutArithmetic
import audit.NativeProof.WideReserve

/-!
Representations after erasing refinements and resolving the by-value
dependencies of Core types. An edge points to an earlier entry. A pointer
or vector header needs no edge to the pointee, so a recursive list of
boxed nodes has a finite representation. Aliases retain the pointer niche,
but an option that uses it cannot offer that niche to a second option.

The model assumes a 64-bit ABI with natural alignments for integer carriers,
including 16 for the wide carrier. BigInt and BigUint share a record of one
word and one pointer, whose magnitude is stored elsewhere. An atomic uses the
size and alignment of its non-wide integer carrier. The C side computes layouts of the emitted
fields. The interpreter side checks each arithmetic operation.
-/
namespace NativeProof.ElementLayout

open LayoutArithmetic
open ByteReserve (Word)
open WideReserve (Plan nativePlan interpPlan)

inductive Leaf where
  | unit | bool | i8 | i16 | i32 | i64 | i128
  | big | box | shared | task | slice | vector
  deriving DecidableEq, Repr

inductive Node (α : Type) where
  | leaf (kind : Leaf)
  | refine (base : α)
  | atomic (value : α)
  | mutex (value : α)
  | option (payload : α)
  | array (element : α) (length : Nat)
  | record (fields : List α)
  | variants (arms : List (List α))

structure Info (α : Type) where
  layout : α
  niche : Bool := false
  deriving DecidableEq, Repr

abbrev Native := Info Layout
abbrev Checked := Info (Option Layout)

def encode (x : Native) : Checked := ⟨fit x.layout, x.niche⟩
def Good (x : Native) : Prop :=
  0 < x.layout.size ∧ (x.niche = true → x.layout = ⟨8, 8⟩)

def cLeaf : Leaf → Native
  | .unit => ⟨abiRecord [⟨1, 1⟩], false⟩
  | .bool | .i8 => ⟨⟨1, 1⟩, false⟩
  | .i16 => ⟨⟨2, 2⟩, false⟩
  | .i32 => ⟨⟨4, 4⟩, false⟩
  | .i64 | .task => ⟨⟨8, 8⟩, false⟩
  | .i128 => ⟨⟨16, 16⟩, false⟩
  | .box | .shared => ⟨⟨8, 8⟩, true⟩
  | .big | .slice => ⟨abiRecord [⟨8, 8⟩, ⟨8, 8⟩], false⟩
  | .vector => ⟨abiRecord [⟨8, 8⟩, ⟨8, 8⟩, ⟨8, 8⟩], false⟩

def rustLeaf : Leaf → Checked
  | .unit | .bool | .i8 => ⟨some ⟨1, 1⟩, false⟩
  | .i16 => ⟨some ⟨2, 2⟩, false⟩
  | .i32 => ⟨some ⟨4, 4⟩, false⟩
  | .i64 | .task => ⟨some ⟨8, 8⟩, false⟩
  | .i128 => ⟨some ⟨16, 16⟩, false⟩
  | .box | .shared => ⟨some ⟨8, 8⟩, true⟩
  | .big | .slice => ⟨some ⟨16, 8⟩, false⟩
  | .vector => ⟨some ⟨24, 8⟩, false⟩

/-- The C union omits empty variants. A fieldless enumeration only has a tag. -/
def cEnum (arms : List (List Layout)) : Layout :=
  let members := arms.filter fun xs => !xs.isEmpty
  if members.isEmpty then abiRecord [⟨4, 4⟩]
  else abiRecord [⟨4, 4⟩, abiUnion (members.map abiRecord)]

def rustEnum (arms : List (List (Option Layout))) : Option Layout :=
  if arms.all List.isEmpty then some ⟨4, 4⟩
  else checkedRecord [some ⟨4, 4⟩, checkedUnion (arms.map checkedRecord)]

variable {α : Type}

def emit (env : α → Native) : Node α → Native
  | .leaf k => cLeaf k
  | .refine x => env x
  | .atomic x => ⟨(env x).layout, false⟩
  | .mutex x => ⟨abiRecord [abiRecord [⟨4, 4⟩], (env x).layout], false⟩
  | .option x =>
    ⟨if (env x).niche then (env x).layout else abiRecord [⟨1, 1⟩, (env x).layout], false⟩
  | .array x n =>
    ⟨if n = 0 then abiRecord [⟨1, 1⟩] else abiArray (env x).layout n, false⟩
  | .record fields =>
    ⟨if fields.isEmpty then abiRecord [⟨1, 1⟩]
      else abiRecord (fields.map fun x => (env x).layout), false⟩
  | .variants arms => ⟨cEnum (arms.map fun xs => xs.map fun x => (env x).layout), false⟩

def interp (env : α → Checked) : Node α → Checked
  | .leaf k => rustLeaf k
  | .refine x => env x
  | .atomic x => ⟨(env x).layout, false⟩
  | .mutex x => ⟨checkedRecord [some ⟨4, 4⟩, (env x).layout], false⟩
  | .option x =>
    ⟨if (env x).niche then some ⟨8, 8⟩ else checkedRecord [some ⟨1, 1⟩, (env x).layout], false⟩
  | .array _ 0 => ⟨some ⟨1, 1⟩, false⟩
  | .array x (n+1) => ⟨checkedArray (env x).layout (n+1), false⟩
  | .record fields => ⟨checkedRecord (fields.map fun x => (env x).layout), false⟩
  | .variants arms => ⟨rustEnum (arms.map fun xs => xs.map fun x => (env x).layout), false⟩

-- The C wrapper is a record with one atomic integer field. Under the
-- carrier ABI, wrapping any supported width adds no padding or alignment.
theorem atomic_record (env : α → Native) (i : α)
    (carrier : (env i).layout = ⟨1, 1⟩ ∨ (env i).layout = ⟨2, 2⟩ ∨
      (env i).layout = ⟨4, 4⟩ ∨ (env i).layout = ⟨8, 8⟩) :
    (emit env (.atomic i)).layout = abiRecord [(env i).layout] := by
  change (env i).layout = _
  rcases carrier with h | h | h | h <;> rw [h] <;> rfl

private theorem empties (arms : List (List Layout)) :
    ((arms.map (List.map fit)).all List.isEmpty) =
    (arms.filter fun xs => !xs.isEmpty).isEmpty := by
  induction arms with
  | nil => rfl
  | cons xs rest ih => cases xs <;> simp [ih]

theorem enum_eq (arms : List (List Layout)) :
    rustEnum (arms.map (List.map fit)) = fit (cEnum arms) := by
  unfold rustEnum cEnum
  dsimp only
  rw [empties]
  split
  · rfl
  · have h : (arms.map (List.map fit)).map checkedRecord = (arms.map abiRecord).map fit := by
      simp only [List.map_map, Function.comp_def, record_eq]
    rw [h, union_eq, union_skip_empty]
    exact record_eq [⟨4, 4⟩, abiUnion (arms.map abiRecord)]

theorem good_emit (env : α → Native) (h : ∀ x, Good (env x)) (node : Node α) :
    Good (emit env node) := by
  cases node with
  | leaf k =>
    change Good (cLeaf k)
    cases k <;> exact ⟨by decide, by decide⟩
  | refine x => exact h x
  | atomic x => exact ⟨(h x).1, by simp [emit]⟩
  | mutex x => exact ⟨record_pos _, by simp [emit]⟩
  | option x =>
    refine ⟨?_, by simp [emit]⟩
    simp only [emit]
    split
    · exact (h x).1
    · exact record_pos _
  | array x n =>
    refine ⟨?_, by simp [emit]⟩
    simp only [emit]
    split
    · exact record_pos _
    · exact Nat.mul_pos (h x).1 (by omega)
  | record fields =>
    refine ⟨?_, by simp [emit]⟩
    cases fields <;> exact record_pos _
  | variants arms =>
    refine ⟨?_, by simp [emit]⟩
    simp only [emit, cEnum]
    split <;> exact record_pos _

theorem node_eq (env : α → Native) (h : ∀ x, Good (env x)) (node : Node α) :
    interp (encode ∘ env) node = encode (emit env node) := by
  cases node with
  | leaf k => cases k <;> rfl
  | refine x => rfl
  | atomic x => rfl
  | mutex x =>
    exact congrArg (fun v => Info.mk v false) (record_eq [⟨4, 4⟩, (env x).layout])
  | option x =>
    simp only [interp, emit, Function.comp_apply, encode]
    split
    · rw [(h x).2 (by assumption)]; rfl
    · exact congrArg (fun v => Info.mk v false) (record_eq [⟨1, 1⟩, (env x).layout])
  | array x n =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun v => Info.mk v false) (array_eq (env x).layout (n+1) (by omega))
  | record xs =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hr := record_eq ((x :: xs).map fun i => (env i).layout)
      rw [List.map_map] at hr
      exact congrArg (fun v => Info.mk v false) hr
  | variants arms =>
    have hv := enum_eq (arms.map fun xs => xs.map fun i => (env i).layout)
    simp only [List.map_map, Function.comp_def] at hv
    exact congrArg (fun v => Info.mk v false) hv

/-- A finite graph in dependency order. Slot zero is the most recent node.
The same slot may be used in many fields, including in later aliases. -/
inductive Graph : Nat → Type where
  | empty : Graph 0
  | push {n : Nat} (g : Graph n) (node : Node (Fin n)) : Graph (n+1)

variable {n : Nat}

def run {β : Type} (f : ∀ {k}, (Fin k → β) → Node (Fin k) → β) :
    {k : Nat} → Graph k → Fin k → β
  | _, .empty => Fin.elim0
  | _, .push g node => Fin.cases (f (run f g) node) (run f g)

def native (g : Graph n) := run (fun env => emit env) g
def checked (g : Graph n) := run (fun env => interp env) g

theorem graph_good (g : Graph n) (i : Fin n) : Good (native g i) := by
  induction g with
  | empty => exact Fin.elim0 i
  | push g node ih =>
    cases i using Fin.cases with
    | zero => exact good_emit (native g) ih node
    | succ j => exact ih j

theorem graph_eq (g : Graph n) : checked g = encode ∘ native g := by
  induction g with
  | empty => funext i; exact Fin.elim0 i
  | push g node ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      change interp (checked g) node = encode (emit (native g) node)
      rw [ih, node_eq _ (graph_good g)]
    | succ j => exact congrFun ih j

def stride (g : Graph n) (i : Fin n) : Option Nat :=
  (checked g i).layout.map Layout.size

theorem stride_eq (g : Graph n) (i : Fin n) :
    stride g i = if (native g i).layout.size < 2 ^ 64 then some (native g i).layout.size else none := by
  rw [stride, graph_eq]
  simp only [Function.comp_apply, encode, fit]
  split <;> rfl

/-- Composes the layout calculation with both 64-bit growth decisions.
A representable target size is positive by construction, including sentinels. -/
theorem reservation (g : Graph n) (i : Fin n) (len cap add : Word) (valid : len ≤ cap)
    (bound : (native g i).layout.size < 2 ^ 64) :
    nativePlan len cap add (BitVec.ofNat 64 (native g i).layout.size) =
    interpPlan len.toNat cap.toNat add.toNat ((stride g i).getD 0) := by
  have nz : BitVec.ofNat 64 (native g i).layout.size ≠ 0 := by
    have pos := (graph_good g i).1
    intro eq
    have he := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at he
    exact (Nat.ne_of_gt pos) he
  rw [WideReserve.agree _ _ _ _ valid nz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
      stride_eq, if_pos bound]
  rfl

/-- An oversized element cannot silently wrap to a small stride. -/
theorem oversized (g : Graph n) (i : Fin n) (len cap add : Nat)
    (large : 2 ^ 64 ≤ (native g i).layout.size) (growth : cap < len + add) :
    stride g i = none ∧ interpPlan len cap add ((stride g i).getD 0) = .refuse := by
  rw [stride_eq, if_neg (by omega)]
  refine ⟨rfl, ?_⟩
  simp only [interpPlan, ByteReserve.checkedAdd, Option.getD_none, WideReserve.slots, Nat.div_zero]
  by_cases h : len + add < 2 ^ 64
  · simp only [if_pos h, if_neg (by omega : ¬len + add ≤ cap), if_neg (by omega : ¬len + add ≤ 0)]
  · rw [if_neg h]

run_cmd do
  checkNativeProofAxioms ``atomic_record
  checkNativeProofAxioms ``enum_eq
  checkNativeProofAxioms ``node_eq
  checkNativeProofAxioms ``graph_good
  checkNativeProofAxioms ``graph_eq
  checkNativeProofAxioms ``stride_eq
  checkNativeProofAxioms ``reservation
  checkNativeProofAxioms ``oversized

end NativeProof.ElementLayout
