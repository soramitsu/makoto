import audit.NativeProof.ElementLayout

/-!
Demand-driven interpretation of one fixed layout graph. Each nominal
declaration has one slot, shared by every reference to that declaration.
A hit on an oversized type returns the stored failure. Non-nominal nodes
are recomputed. Siblings see all earlier insertions, even on failure.

The map is indexed by slots of the dependency-ordered graph. This models
lookup and insertion under the same program, assuming a consistent
renaming from TypeId to the corresponding nominal slot.

This is the recursion of the Rust interpreter of revision 48cecfbf, which
also stored refinements. LayoutTable has the table of toolchain/interp.
-/
namespace NativeProof.LayoutCache
open LayoutArithmetic ElementLayout

variable {n : Nat} {α : Type}

abbrev Result := Option Layout
abbrev Cache (n : Nat) := Fin n → Option Result
abbrev Query (n : Nat) := Cache n → Result × Cache n

def empty : Cache n := fun _ => none

def nominal : Node α → Bool
  | .record _ | .variants _ | .refine _ => true
  | _ => false

-- Type inspection for Option does not compute a layout or populate
-- the cache. A refinement delegates to its base, but an Option does not.
def pointer (env : α → Bool) : Node α → Bool
  | .leaf .box | .leaf .shared => true
  | .refine i => env i
  | _ => false

def niche (g : Graph n) := run (fun env => pointer env) g

theorem niche_eq (g : Graph n) (i : Fin n) : niche g i = (checked g i).niche := by
  induction g with
  | empty => exact Fin.elim0 i
  | push g node ih =>
    cases i using Fin.cases with
    | succ j => exact ih j
    | zero =>
      change pointer (niche g) node = (interp (checked g) node).niche
      cases node with
      | leaf k => cases k <;> rfl
      | refine j => exact ih j
      | array _ m => cases m <;> rfl
      | _ => rfl

-- The iterators stop fetching dependencies as soon as a field, arm
-- or intermediate calculation fails.
def collect (combine : Layout → Layout → Result) (read : α → Query n) :
    List α → Result → Query n
  | [], acc, c => (acc.bind checkedFinish, c)
  | _ :: _, none, c => (none, c)
  | i :: rest, some acc, c =>
    let r := read i c
    collect combine read rest (r.1.bind (combine acc)) r.2

def record (read : α → Query n) (fields : List α) : Query n :=
  collect checkedField read fields (some ⟨0, 1⟩)

def variants (read : α → Query n) (arms : List (List α)) : Query n := fun c =>
  if arms.all List.isEmpty then (some ⟨4, 4⟩, c) else
    let u := collect (fun a x => some (arm a x)) (record read) arms (some ⟨1, 1⟩) c
    (checkedRecord [some ⟨4, 4⟩, u.1], u.2)

def after (f : Result → Result) (read : Query n) : Query n := fun c =>
  let r := read c
  (f r.1, r.2)

def descend (read : α → Query n) (base : α → Bool) : Node α → Query n
  | .leaf k => fun c => ((rustLeaf k).layout, c)
  | .refine i => read i
  | .atomic i => read i
  | .mutex i => after (fun x => checkedRecord [some ⟨4, 4⟩, x]) (read i)
  | .option i =>
    if base i then fun c => (some ⟨8, 8⟩, c)
    else after (fun x => checkedRecord [some ⟨1, 1⟩, x]) (read i)
  | .array _ 0 => fun c => (some ⟨1, 1⟩, c)
  | .array i (m+1) => after (fun x => checkedArray x (m+1)) (read i)
  | .record fields => record read fields
  | .variants arms => variants read arms

def tail (c : Cache (n+1)) : Cache n := fun i => c i.succ
def push (slot : Option Result) (c : Cache n) : Cache (n+1) := Fin.cases slot c

def atRoot (memo : Bool) (compute : Query n) : Query (n+1) := fun c =>
  match memo, c 0 with
  | true, some stored => (stored, c)
  | _, _ =>
    let r := compute (tail c)
    (r.1, push (if memo then some r.1 else c 0) r.2)

def below (compute : Query n) : Query (n+1) := fun c =>
  let r := compute (tail c)
  (r.1, push (c 0) r.2)

def walk : {k : Nat} → Graph k → Fin k → Query k
  | _, .empty, i => Fin.elim0 i
  | _, .push g node, i => Fin.cases
      (atRoot (nominal node) (descend (walk g) (niche g) node))
      (fun j => below (walk g j)) i

def Sound (g : Graph n) (c : Cache n) : Prop :=
  ∀ i v, c i = some v → v = (checked g i).layout

def Extends (c d : Cache n) : Prop := ∀ i v, c i = some v → d i = some v

theorem empty_sound (g : Graph n) : Sound g empty := by
  intro i v h
  cases h

private theorem unchanged (c : Cache n) : Extends c c := fun _ _ h => h

private theorem preserve {c d e : Cache n} (h : Extends c d) (h' : Extends d e) :
    Extends c e := fun i v old => h' i v (h i v old)

def Correct (g : Graph n) (read : Query n) (expected : Result) : Prop :=
  ∀ c, Sound g c → (read c).1 = expected ∧ Sound g (read c).2 ∧ Extends c (read c).2

private theorem collect_none (f : Layout → Layout → Result) (xs : List Result) :
    xs.foldl (step f) none = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

private theorem collect_eq (g : Graph n) (read : α → Query n) (expected : α → Result)
    (ok : ∀ i, Correct g (read i) (expected i)) (f : Layout → Layout → Result)
    (xs : List α) (acc : Result) :
    Correct g (collect f read xs acc) (((xs.map expected).foldl (step f) acc).bind checkedFinish) := by
  induction xs generalizing acc with
  | nil => exact fun c h => ⟨rfl, h, unchanged c⟩
  | cons x xs ih =>
    intro c h
    cases acc with
    | none =>
      rw [collect_none]
      exact ⟨rfl, h, unchanged c⟩
    | some a =>
      obtain ⟨value, sound, grows⟩ := ok x c h
      obtain ⟨result, sound', grows'⟩ :=
        ih ((read x c).1.bind (f a)) _ sound
      refine ⟨?_, sound', preserve grows grows'⟩
      rw [List.map_cons, List.foldl_cons, ← value]
      exact result

private theorem record_eq (g : Graph n) (read : α → Query n) (expected : α → Result)
    (ok : ∀ i, Correct g (read i) (expected i)) (xs : List α) :
    Correct g (record read xs) (checkedRecord (xs.map expected)) :=
  collect_eq g read expected ok checkedField xs _

private theorem variants_eq (g : Graph n) (read : α → Query n) (expected : α → Result)
    (ok : ∀ i, Correct g (read i) (expected i)) (xs : List (List α)) :
    Correct g (variants read xs) (rustEnum (xs.map (List.map expected))) := by
  intro c h
  have test : (xs.map (List.map expected)).all List.isEmpty = xs.all List.isEmpty := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [ih]
  unfold variants rustEnum
  rw [test]
  split
  · exact ⟨rfl, h, unchanged c⟩
  · obtain ⟨value, sound, grows⟩ :=
      collect_eq g (record read) (fun fields => checkedRecord (fields.map expected))
        (record_eq _ _ _ ok) (fun a x => some (arm a x)) xs (some ⟨1, 1⟩) c h
    refine ⟨?_, sound, grows⟩
    simp only [value, checkedUnion, List.map_map, Function.comp_def]

private theorem descend_eq (g : Graph n) (read : Fin n → Query n)
    (ok : ∀ i, Correct g (read i) (checked g i).layout)
    (node : Node (Fin n)) :
    Correct g (descend read (niche g) node) (interp (checked g) node).layout := by
  intro c h
  cases node with
  | leaf k => exact ⟨rfl, h, unchanged c⟩
  | refine i => exact ok i c h
  | atomic i => exact ok i c h
  | mutex i =>
    obtain ⟨value, sound, grows⟩ := ok i c h
    exact ⟨by simp only [descend, after, interp, value], sound, grows⟩
  | option i =>
    simp only [descend, niche_eq, interp]
    split
    · exact ⟨rfl, h, unchanged c⟩
    · obtain ⟨value, sound, grows⟩ := ok i c h
      exact ⟨by simp only [after, value], sound, grows⟩
  | array i m =>
    cases m with
    | zero => exact ⟨rfl, h, unchanged c⟩
    | succ m =>
      obtain ⟨value, sound, grows⟩ := ok i c h
      exact ⟨by simp only [descend, after, interp, value], sound, grows⟩
  | record xs => exact record_eq _ _ _ ok xs c h
  | variants xs => exact variants_eq _ _ _ ok xs c h

private theorem tail_sound {g : Graph n} {node : Node (Fin n)} {c : Cache (n+1)}
    (h : Sound (.push g node) c) : Sound g (tail c) := fun i => h i.succ

private theorem rebuild {g : Graph n} {node : Node (Fin n)} {c : Cache (n+1)}
    {d : Cache n} {slot : Option Result} (right : ∀ v, slot = some v →
      v = (interp (checked g) node).layout)
    (kept : ∀ v, c 0 = some v → slot = some v)
    (sound : Sound g d) (grows : Extends (tail c) d) :
    Sound (.push g node) (push slot d) ∧ Extends c (push slot d) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact right
    | succ j => exact sound j
  · intro i
    cases i using Fin.cases with
    | zero => exact kept
    | succ j => exact grows j

theorem walk_eq (g : Graph n) (i : Fin n) :
    Correct g (walk g i) (checked g i).layout := by
  induction g with
  | empty => exact Fin.elim0 i
  | push g node ih =>
    intro c h
    cases i using Fin.cases with
    | succ j =>
      obtain ⟨value, sound, grows⟩ := ih j _ (tail_sound h)
      exact ⟨value, rebuild (h 0) (fun _ old => old) sound grows⟩
    | zero =>
      let query := descend (walk g) (niche g) node
      change (atRoot (nominal node) query c).1 = (interp (checked g) node).layout ∧
        Sound (.push g node) (atRoot (nominal node) query c).2 ∧
        Extends c (atRoot (nominal node) query c).2
      have fresh : (query (tail c)).1 = (interp (checked g) node).layout ∧
          Sound g (query (tail c)).2 ∧ Extends (tail c) (query (tail c)).2 :=
        descend_eq g _ ih node _ (tail_sound h)
      obtain ⟨value, sound, grows⟩ := fresh
      cases memo : nominal node with
      | false =>
        simp only [atRoot, Bool.false_eq_true, if_false]
        exact ⟨value, rebuild (h 0) (fun _ old => old) sound grows⟩
      | true =>
        cases hit : c 0 with
        | none =>
          simp only [atRoot, hit, if_true]
          refine ⟨value, rebuild ?_ ?_ sound grows⟩
          · intro v hv
            exact (Option.some.inj hv).symm.trans value
          · simp [hit]
        | some v =>
          simp only [atRoot, hit]
          exact ⟨h 0 _ hit, h, unchanged c⟩

theorem cold_layout (g : Graph n) (i : Fin n) :
    (walk g i empty).1 = (checked g i).layout :=
  (walk_eq g i _ (empty_sound g)).1

theorem cold_stride (g : Graph n) (i : Fin n) :
    (walk g i empty).1.map Layout.size = stride g i := by
  rw [cold_layout]
  rfl

def cached (g : Graph n) := run (fun _ => nominal) g

private theorem push_tail (c : Cache (n+1)) : push (c 0) (tail c) = c := by
  funext i
  cases i using Fin.cases <;> rfl

theorem hit (g : Graph n) (i : Fin n) (memo : cached g i = true)
    (c : Cache n) (v : Result) (stored : c i = some v) :
    walk g i c = (v, c) := by
  induction g with
  | empty => exact Fin.elim0 i
  | push g node ih =>
    cases i using Fin.cases with
    | zero =>
      change nominal node = true at memo
      change atRoot (nominal node) _ c = _
      simp only [atRoot, memo, stored]
    | succ j =>
      change below (walk g j) c = _
      simp only [below, ih j memo (tail c) stored, push_tail]

theorem stored (g : Graph n) (i : Fin n) (memo : cached g i = true) (c : Cache n) :
    (walk g i c).2 i = some (walk g i c).1 := by
  induction g with
  | empty => exact Fin.elim0 i
  | push g node ih =>
    cases i using Fin.cases with
    | zero =>
      change nominal node = true at memo
      let query := descend (walk g) (niche g) node
      change (atRoot (nominal node) query c).2 0 = some (atRoot (nominal node) query c).1
      cases v : c 0 <;> simp only [atRoot, memo, v, if_true, push, Fin.cases_zero]
    | succ j => exact ih j memo (tail c)

/-- Every query runs against the state left by its predecessor. -/
def requests (g : Graph n) : List (Fin n) → Cache n → List Result × Cache n
  | [], c => ([], c)
  | i :: ids, c =>
    let first := walk g i c
    let rest := requests g ids first.2
    (first.1 :: rest.1, rest.2)

theorem requests_eq (g : Graph n) (ids : List (Fin n)) (c : Cache n) (h : Sound g c) :
    (requests g ids c).1 = ids.map (fun i => (checked g i).layout) ∧
    Sound g (requests g ids c).2 ∧ Extends c (requests g ids c).2 := by
  induction ids generalizing c with
  | nil => exact ⟨rfl, h, unchanged c⟩
  | cons i ids ih =>
    obtain ⟨value, sound, grows⟩ := walk_eq g i c h
    obtain ⟨values, sound', grows'⟩ := ih _ sound
    refine ⟨?_, sound', preserve grows grows'⟩
    simp only [requests, List.map_cons, value, values]

/-- No assumptions on the starting contents are needed for a history
of requests started from the interpreter's empty cache. -/
theorem warm_layout (g : Graph n) (ids : List (Fin n)) (i : Fin n) :
    (walk g i (requests g ids empty).2).1 = (checked g i).layout :=
  (walk_eq _ _ _ (requests_eq g ids _ (empty_sound g)).2.1).1

/-- A visited nominal slot remains a hit across any intervening queries,
including when its layout overflowed. -/
theorem reuse (g : Graph n) (i : Fin n) (memo : cached g i = true)
    (c : Cache n) (h : Sound g c) (ids : List (Fin n)) :
    let d := (requests g ids (walk g i c).2).2
    walk g i d = ((checked g i).layout, d) := by
  obtain ⟨value, sound, _⟩ := walk_eq g i c h
  have keeps := (requests_eq g ids _ sound).2.2
  exact hit g i memo _ _ (keeps i _ (value ▸ stored g i memo c))

theorem oversized_hit (g : Graph n) (i : Fin n) (memo : cached g i = true)
    (large : 2 ^ 64 ≤ (native g i).layout.size) (ids : List (Fin n)) :
    let d := (requests g ids (walk g i empty).2).2
    walk g i d = (none, d) := by
  have result : (checked g i).layout = none := by
    rw [graph_eq]
    exact if_neg (Nat.not_lt.mpr large)
  exact result ▸ reuse g i memo _ (empty_sound g) ids

-- The first field overflows after four legal array bounds. Its failure is
-- memoized, the second nominal field is untouched and the parent caches
-- the failure too. A zero-length wrapper skips that dependency entirely.
private def huge : Graph 6 :=
  let g := Graph.empty.push (.leaf .i128)
  let g := g.push (.array 0 65535)
  let g := g.push (.array 0 65535)
  let g := g.push (.array 0 65535)
  let g := g.push (.array 0 65535)
  g.push (.record [0])

theorem short_circuit :
    let g := (huge.push (.record [])).push (.record [1, 0])
    let r := walk g 0 empty
    r.1 = none ∧ r.2 0 = some none ∧ r.2 1 = none ∧ r.2 2 = some none := by
  decide +kernel

theorem zero_length :
    let r := walk (huge.push (.array 0 0)) 0 empty
    r.1 = some ⟨1, 1⟩ ∧ r.2 1 = none := by decide +kernel

theorem nullable_refinement :
    let ptr := (Graph.empty.push (.leaf .box)).push (.refine 0)
    let r := walk (ptr.push (.option 0)) 0 empty
    r.1 = some ⟨8, 8⟩ ∧ r.2 1 = none := by decide +kernel

-- An atomic cell delegates to the actual payload. Looking up only the
-- integer width would produce the same size and miss the refinement slot.
theorem refined_atomic :
    let count := (Graph.empty.push (.leaf .i32)).push (.refine 0)
    let r := walk (count.push (.atomic 0)) 0 empty
    r.1 = some ⟨4, 4⟩ ∧ r.2 0 = none ∧ r.2 1 = some (some ⟨4, 4⟩) ∧
      r.2 2 = none := by decide +kernel

-- Even two same-length graphs need independent caches. Using the result
-- of an empty record as a hit for a tag-only enum returns the wrong size.
theorem changed_program :
    let recordGraph := Graph.empty.push (.record [])
    let enumGraph := Graph.empty.push (.variants [[], []])
    let wrong := (walk recordGraph 0 empty).2
    (walk enumGraph 0 wrong).1 = some ⟨1, 1⟩ ∧
      (walk enumGraph 0 empty).1 = some ⟨4, 4⟩ := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``niche_eq
  checkNativeProofAxioms ``empty_sound
  checkNativeProofAxioms ``walk_eq
  checkNativeProofAxioms ``cold_layout
  checkNativeProofAxioms ``cold_stride
  checkNativeProofAxioms ``hit
  checkNativeProofAxioms ``stored
  checkNativeProofAxioms ``requests_eq
  checkNativeProofAxioms ``warm_layout
  checkNativeProofAxioms ``reuse
  checkNativeProofAxioms ``oversized_hit
  checkNativeProofAxioms ``short_circuit
  checkNativeProofAxioms ``zero_length
  checkNativeProofAxioms ``nullable_refinement
  checkNativeProofAxioms ``refined_atomic
  checkNativeProofAxioms ``changed_program

end NativeProof.LayoutCache
