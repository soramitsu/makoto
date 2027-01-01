import audit.NativeProof.ElementLayout

/-!
The element sizes of the interpreter in toolchain/interp. `look` is its
function `layout`, which computes a type from its parts, except that structs,
enumerations and refinements come from a table with one entry each. An entry
that is not there yet is reported as missing. `stride` then computes that entry with
`entry`, its function `record`, and stores it. A size above 2^62, the most
bytes that a vector can have, is an answer of its own.

The theorems say that every answer from a table filled in any such order is
the layout of the emitted C, and that the reservation then takes the same
decision as the C helper. That `stride` always gets an answer is not stated
here. layout_cases checks it for all its types.
-/
namespace NativeProof.LayoutTable
open LayoutArithmetic ElementLayout
open ByteReserve (Word)
open WideReserve (nativePlan interpPlan slots)

def budget : Nat := 2 ^ 62
def pack (l : Layout) : Option Layout := if l.size ≤ budget then some l else none

-- None stands for a size above the budget.
abbrev Size := Option Layout

def extend (r x : Layout) : Size := pack (field r x)
def close (r : Layout) : Size := pack (finish r)
def record (xs : List Size) : Size := (xs.foldl (step extend) (some ⟨0, 1⟩)).bind close
def array (x : Size) (n : Nat) : Size :=
  x.bind fun l => if budget / n < l.size then none else pack (abiArray l n)

private theorem pack_large {l : Layout} (h : budget < l.size) : pack l = none :=
  if_neg (by omega)

private theorem pack_small {l : Layout} (h : l.size ≤ budget) : pack l = some l := if_pos h

private theorem extend_eq (r x : Layout) : step extend (pack r) (pack x) = pack (field r x) := by
  have h := pad_ge r.size x.align
  have size : (field r x).size = pad r.size x.align + x.size := rfl
  by_cases hr : r.size ≤ budget
  · by_cases hx : x.size ≤ budget
    · rw [pack_small hr, pack_small hx]; rfl
    · rw [pack_large (l := x) (by omega), pack_large (l := field r x) (by omega), pack_small hr]; rfl
  · rw [pack_large (l := r) (by omega), pack_large (l := field r x) (by omega)]; rfl

private theorem fold_eq (xs : List Layout) (r : Layout) :
    (xs.map pack).foldl (step extend) (pack r) = pack (xs.foldl field r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, extend_eq, ih]

private theorem finish_ge (r : Layout) : r.size ≤ (finish r).size :=
  Nat.le_trans (Nat.le_max_right 1 r.size) (pad_ge _ _)

private theorem close_eq (r : Layout) : (pack r).bind close = pack (finish r) := by
  have h := finish_ge r
  by_cases hr : r.size ≤ budget
  · rw [pack_small hr]; rfl
  · rw [pack_large (l := r) (by omega), pack_large (l := finish r) (by omega)]; rfl

theorem record_eq (xs : List Layout) : record (xs.map pack) = pack (abiRecord xs) := by
  unfold record abiRecord
  rw [show some (Layout.mk 0 1) = pack ⟨0, 1⟩ from rfl, fold_eq, close_eq]

theorem array_eq (l : Layout) (n : Nat) (h : 0 < n) : array (pack l) n = pack (abiArray l n) := by
  have size : (abiArray l n).size = l.size * n := rfl
  by_cases hl : l.size ≤ budget
  · rw [pack_small hl, array, Option.bind_some]
    split
    · rename_i large
      rw [Nat.div_lt_iff_lt_mul h] at large
      exact (pack_large (by omega)).symm
    · rfl
  · have := Nat.le_mul_of_pos_right l.size h
    rw [pack_large (l := l) (by omega), pack_large (l := abiArray l n) (by omega)]; rfl

/-! The union of the variants, from the largest one so far. -/

private theorem arms_ge (xs : List Layout) (u : Layout) : u.size ≤ (xs.foldl arm u).size := by
  induction xs generalizing u with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (arm u x))

private theorem tagged_ge (l : Layout) : l.size ≤ (abiRecord [⟨4, 4⟩, l]).size := by
  refine Nat.le_trans ?_ (finish_ge _)
  exact Nat.le_add_left _ _

private theorem tagged_eq (u : Layout) :
    ((close u).bind fun l => record [some ⟨4, 4⟩, some l]) = pack (abiRecord [⟨4, 4⟩, finish u]) := by
  have h := tagged_ge (finish u)
  by_cases hu : (finish u).size ≤ budget
  · have r := record_eq [⟨4, 4⟩, finish u]
    rw [List.map_cons, List.map_cons, List.map_nil, pack_small hu] at r
    rw [close, pack_small hu, Option.bind_some]
    exact r
  · rw [close, pack_large (l := finish u) (by omega),
      pack_large (l := abiRecord [⟨4, 4⟩, finish u]) (by omega)]
    rfl

variable {α : Type}

-- The first None is a missing entry, the second a size above the budget. The
-- variants after one of such a size are not looked at.
def arms (env : α → Option Size) : List (List α) → Layout → Option Size
  | [], u => some ((close u).bind fun l => record [some ⟨4, 4⟩, some l])
  | fields :: rest, u => (fields.mapM env).bind fun xs =>
      match record xs with
      | none => some none
      | some l => arms env rest (arm u l)

def leaf : Leaf → Size
  | .unit | .bool | .i8 => some ⟨1, 1⟩
  | .i16 => some ⟨2, 2⟩
  | .i32 => some ⟨4, 4⟩
  | .i64 | .task | .box | .shared => some ⟨8, 8⟩
  | .i128 => some ⟨16, 16⟩
  | .big | .slice => some ⟨16, 8⟩
  | .vector => some ⟨24, 8⟩

def parts (env : α → Option Size) (niche : α → Bool) : Node α → Option Size
  | .leaf k => some (leaf k)
  | .refine i => env i
  | .atomic i => env i
  | .mutex i => (env i).map fun x => record [some ⟨4, 4⟩, x]
  | .option i =>
    if niche i then some (some ⟨8, 8⟩) else (env i).map fun x => record [some ⟨1, 1⟩, x]
  | .array _ 0 => some (some ⟨1, 1⟩)
  | .array i (m+1) => (env i).map fun x => array x (m+1)
  | .record fields => (fields.mapM env).map record
  | .variants all => if all.all List.isEmpty then some (some ⟨4, 4⟩) else arms env all ⟨1, 1⟩

def Known (env : α → Option Size) (types : α → Native) : Prop :=
  ∀ x v, env x = some v → v = pack (types x).layout

private theorem fields_eq {env : α → Option Size} {types : α → Native} (known : Known env types)
    (fields : List α) (xs : List Size) (h : fields.mapM env = some xs) :
    xs = (fields.map fun x => (types x).layout).map pack := by
  induction fields generalizing xs with
  | nil => simpa using h.symm
  | cons x rest ih =>
    rw [List.mapM_cons] at h
    cases hx : env x with
    | none => simp [hx] at h
    | some v =>
      cases hr : rest.mapM env with
      | none => simp [hx, hr] at h
      | some vs =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        rw [← h, known x v hx, ih vs hr]
        rfl

private theorem arms_eq {env : α → Option Size} {types : α → Native} (known : Known env types)
    (all : List (List α)) (u : Layout) (v : Size) (h : arms env all u = some v) :
    v = pack (abiRecord [⟨4, 4⟩,
      finish ((all.map fun xs => abiRecord (xs.map fun x => (types x).layout)).foldl arm u)]) := by
  induction all generalizing u with
  | nil =>
    simp only [arms, Option.some.injEq] at h
    rw [← h]
    exact tagged_eq u
  | cons fields rest ih =>
    cases hf : fields.mapM env with
    | none => simp [arms, hf] at h
    | some xs =>
      have layout := fields_eq known fields xs hf
      have one : record xs = pack (abiRecord (fields.map fun x => (types x).layout)) := by
        rw [layout, record_eq]
      rw [List.map_cons, List.foldl_cons]
      by_cases small : (abiRecord (fields.map fun x => (types x).layout)).size ≤ budget
      · rw [pack_small small] at one
        simp only [arms, hf, Option.bind_some, one] at h
        exact ih _ h
      · rw [pack_large (by omega)] at one
        simp only [arms, hf, Option.bind_some, one, Option.some.injEq] at h
        rw [← h]
        have grows := arms_ge (rest.map fun xs => abiRecord (xs.map fun x => (types x).layout))
          (arm u (abiRecord (fields.map fun x => (types x).layout)))
        have here : (abiRecord (fields.map fun x => (types x).layout)).size ≤
            (arm u (abiRecord (fields.map fun x => (types x).layout))).size := Nat.le_max_right _ _
        have closed := finish_ge ((rest.map fun xs => abiRecord (xs.map fun x => (types x).layout)).foldl arm
          (arm u (abiRecord (fields.map fun x => (types x).layout))))
        have tagged := tagged_ge (finish ((rest.map fun xs => abiRecord (xs.map fun x => (types x).layout)).foldl arm
          (arm u (abiRecord (fields.map fun x => (types x).layout)))))
        exact (pack_large (by omega)).symm

private theorem fieldless (all : List (List α)) (types : α → Native) (h : all.all List.isEmpty = true) :
    cEnum (all.map fun xs => xs.map fun x => (types x).layout) = ⟨4, 4⟩ := by
  have none : (all.map fun xs => xs.map fun x => (types x).layout).filter (fun xs => !xs.isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro xs mem
    obtain ⟨ys, there, rfl⟩ := List.mem_map.mp mem
    have := List.all_eq_true.mp h ys there
    simpa using this
  unfold cEnum
  dsimp only
  rw [none]
  rfl

private theorem payloads (all : List (List α)) (types : α → Native) (h : ¬all.all List.isEmpty = true) :
    cEnum (all.map fun xs => xs.map fun x => (types x).layout) = abiRecord [⟨4, 4⟩,
      finish ((all.map fun xs => abiRecord (xs.map fun x => (types x).layout)).foldl arm ⟨1, 1⟩)] := by
  have some : ((all.map fun xs => xs.map fun x => (types x).layout).filter (fun xs => !xs.isEmpty)).isEmpty = false := by
    rw [Bool.eq_false_iff]
    intro empty
    apply h
    rw [List.isEmpty_iff, List.filter_eq_nil_iff] at empty
    rw [List.all_eq_true]
    intro ys there
    have := empty _ (List.mem_map_of_mem there)
    simpa using this
  unfold cEnum
  dsimp only
  rw [some, if_neg (by decide), union_skip_empty, abiUnion, List.map_map]
  rfl

theorem parts_eq {env : α → Option Size} {types : α → Native} (known : Known env types)
    (good : ∀ x, Good (types x)) (node : Node α) (v : Size)
    (h : parts env (fun x => (types x).niche) node = some v) :
    v = pack (emit types node).layout := by
  cases node with
  | leaf k =>
    simp only [parts, Option.some.injEq] at h
    rw [← h]
    cases k <;> rfl
  | refine x => exact known x v h
  | atomic x => exact known x v h
  | mutex x =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [known x w hw]
    exact record_eq [⟨4, 4⟩, (types x).layout]
  | option x =>
    simp only [parts] at h
    simp only [emit]
    split at h
    · rename_i niche
      rw [if_pos niche, (good x).2 niche, ← Option.some.inj h]
      rfl
    · rename_i niche
      rw [if_neg niche]
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [known x w hw]
      exact record_eq [⟨1, 1⟩, (types x).layout]
  | array x n =>
    cases n with
    | zero =>
      simp only [parts, Option.some.injEq] at h
      rw [← h]
      rfl
    | succ n =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [known x w hw, array_eq _ _ (by omega)]
      rfl
  | record fields =>
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [fields_eq known fields xs hx, record_eq]
    cases fields <;> rfl
  | variants all =>
    simp only [parts] at h
    simp only [emit]
    split at h
    · rename_i none
      rw [fieldless all types none, ← Option.some.inj h]
      rfl
    · rename_i some
      rw [payloads all types some]
      exact arms_eq known all _ v h

/-! The table has a slot for every node, of which only the named are used. -/

variable {n : Nat}

abbrev Table (n : Nat) := Fin n → Option Size

def named : Node α → Bool
  | .record _ | .variants _ | .refine _ => true
  | _ => false

def tail (c : Table (n+1)) : Table n := fun i => c i.succ

def look : {k : Nat} → Graph k → Table k → Fin k → Option Size
  | _, .empty, _ => Fin.elim0
  | _, .push g node, c => Fin.cases
      (if named node then c 0
        else parts (look g (tail c)) (fun j => (native g j).niche) node)
      (look g (tail c))

def entry : {k : Nat} → Graph k → Table k → Fin k → Option Size
  | _, .empty, _ => Fin.elim0
  | _, .push g node, c => Fin.cases
      (parts (look g (tail c)) (fun j => (native g j).niche) node)
      (entry g (tail c))

def Sound (g : Graph n) (c : Table n) : Prop :=
  ∀ i v, c i = some v → v = pack (native g i).layout

private theorem look_sound (g : Graph n) (c : Table n) (h : Sound g c) : Known (look g c) (native g) := by
  induction g with
  | empty => exact fun i => Fin.elim0 i
  | push g node ih =>
    have below := ih (tail c) fun i => h i.succ
    intro i v found
    cases i using Fin.cases with
    | succ j => exact below j v found
    | zero =>
      change (if named node then c 0 else
        parts (look g (tail c)) (fun j => (native g j).niche) node) = some v at found
      split at found
      · exact h 0 v found
      · exact parts_eq below (graph_good g) node v found

private theorem entry_sound (g : Graph n) (c : Table n) (h : Sound g c) : Known (entry g c) (native g) := by
  induction g with
  | empty => exact fun i => Fin.elim0 i
  | push g node ih =>
    have sound : Sound g (tail c) := fun i => h i.succ
    intro i v found
    cases i using Fin.cases with
    | succ j => exact ih (tail c) sound j v found
    | zero => exact parts_eq (look_sound g _ sound) (graph_good g) node v found

def store (c : Table n) (i : Fin n) (v : Size) : Table n := fun j => if j = i then some v else c j

/-- The tables that requests in any order can leave behind. -/
inductive Filled (g : Graph n) : Table n → Prop
  | new : Filled g fun _ => none
  | store {c : Table n} {i : Fin n} {v : Size} :
      Filled g c → entry g c i = some v → Filled g (store c i v)

theorem filled_sound (g : Graph n) (c : Table n) (h : Filled g c) : Sound g c := by
  induction h with
  | new => intro i v found; cases found
  | store _ computed ih =>
    intro j w found
    simp only [LayoutTable.store] at found
    split at found
    · rename_i same
      rw [same, ← Option.some.inj found]
      exact entry_sound g _ ih _ _ computed
    · exact ih j w found

theorem answer (g : Graph n) (c : Table n) (h : Filled g c) (i : Fin n) (v : Size)
    (found : look g c i = some v) : v = pack (native g i).layout :=
  look_sound g c (filled_sound g c h) i v found

/-- The reservation of an element whose size does not fit is refused by both,
so the interpreter needs no size for it. -/
theorem reservation (g : Graph n) (c : Table n) (h : Filled g c) (i : Fin n) (v : Size)
    (found : look g c i = some v) (len cap add : Word) (valid : len ≤ cap)
    (bound : (native g i).layout.size < 2 ^ 64) :
    nativePlan len cap add (BitVec.ofNat 64 (native g i).layout.size) =
    interpPlan len.toNat cap.toNat add.toNat ((v.map Layout.size).getD 0) := by
  rw [ElementLayout.reservation g i len cap add valid bound, stride_eq, if_pos bound,
    answer g c h i v found]
  unfold pack
  split
  · rfl
  · rename_i large
    have none : slots (native g i).layout.size = 0 := Nat.div_eq_of_lt (by unfold budget at large; unfold ByteReserve.limit; omega)
    simp only [interpPlan, Option.getD_some, Option.map_none, Option.getD_none, none,
      show slots 0 = 0 from rfl]

/-! The controls of layout_cases/types.mkt. -/

-- The plain cell is answered from an empty table. The other one waits for the
-- entry of the refinement and then has the same layout.
theorem refined_atomic :
    let count := (Graph.empty.push (.leaf .i32)).push (.refine 0)
    let cell := count.push (.atomic 0)
    look (count.push (.atomic 1)) (fun _ => none) 0 = some (some ⟨4, 4⟩) ∧
      look cell (fun _ => none) 0 = none ∧ entry cell (fun _ => none) 1 = some (some ⟨4, 4⟩) ∧
      look cell (store (fun _ => none) 1 (some ⟨4, 4⟩)) 0 = some (some ⟨4, 4⟩) := by decide +kernel

private def huge : Graph 6 :=
  let g := Graph.empty.push (.leaf .i128)
  let g := g.push (.array 0 65535)
  let g := g.push (.array 0 65535)
  let g := g.push (.array 0 65535)
  let g := g.push (.array 0 65535)
  g.push (.record [0])

theorem zero_length :
    look (huge.push (.array 0 0)) (fun _ => none) 0 = some (some ⟨1, 1⟩) := by decide +kernel

theorem nullable_refinement :
    let ptr := (Graph.empty.push (.leaf .box)).push (.refine 0)
    look (ptr.push (.option 0)) (fun _ => none) 0 = some (some ⟨8, 8⟩) := by decide +kernel

-- The outer struct needs the entries of both fields, also when one of them
-- is known to be too large. That is then its own answer.
theorem oversized :
    let g := (huge.push (.record [])).push (.record [1, 0])
    let only : Table 8 := store (fun _ => none) 2 none
    look g (fun _ => none) 0 = none ∧ entry g (fun _ => none) 2 = some none ∧
      entry g only 0 = none ∧ entry g only 1 = some (some ⟨1, 1⟩) ∧
      entry g (store only 1 (some ⟨1, 1⟩)) 0 = some none := by decide +kernel

-- A table is right for its own program only.
theorem changed_program :
    let other := Graph.empty.push (.variants [[], []])
    let used : Table 1 := store (fun _ => none) 0 (some ⟨1, 1⟩)
    entry (Graph.empty.push (.record [])) (fun _ => none) 0 = some (some ⟨1, 1⟩) ∧
      look other used 0 = some (some ⟨1, 1⟩) ∧
      entry other (fun _ => none) 0 = some (some ⟨4, 4⟩) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``record_eq
  checkNativeProofAxioms ``array_eq
  checkNativeProofAxioms ``parts_eq
  checkNativeProofAxioms ``filled_sound
  checkNativeProofAxioms ``answer
  checkNativeProofAxioms ``reservation
  checkNativeProofAxioms ``refined_atomic
  checkNativeProofAxioms ``zero_length
  checkNativeProofAxioms ``nullable_refinement
  checkNativeProofAxioms ``oversized
  checkNativeProofAxioms ``changed_program

end NativeProof.LayoutTable
