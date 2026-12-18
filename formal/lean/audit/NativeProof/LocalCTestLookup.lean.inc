import LocalCTestSafety

/-!
The caller checks equality of lengths, then an empty candidate,
then equality of payloads. The first two decisions need no pointer
fields or payload storage. The lookup predicate adds reads of the
index and both lengths at each reached site.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Policy Files Inserts Ready Eval)

def lookup (atSlot stored query : Nat) : Test :=
  let index := Scalar.load atSlot 8
  let x := Scalar.load (stored+8) 8
  let y := Scalar.load (query+8) 8
  let l := Scalar.load stored 8
  let r := Scalar.load query 8
  .both (.predicate 1 index x y (.eq x y))
    (.either (.predicate 2 index x y (.neg (.truth x)))
      (.predicate 3 index x y (.neg (.lookupCompare l r x))))

-- Field addresses of the three live caller variables, after ABI
-- name resolution. The resulting payload pointers may coincide.
def Valid (v : Visible) (m : Memory) (atSlot stored query : Nat) :=
  ∃ i x y, word v m atSlot 8 = some i ∧ word v m (stored+8) 8 = some x ∧
    word v m (query+8) 8 = some y ∧ i < 8 ∧ x ≤ 8 ∧ y ≤ 8 ∧
    (x = y → x ≠ 0 → ∃ l r xs ys,
      word v m stored 8 = some l ∧ word v m query 8 = some r ∧
      l ≠ 0 ∧ r ≠ 0 ∧ bytes v m l x = some xs ∧ bytes v m r x = some ys)

variable {v : Visible} {m : Memory} {atSlot stored query : Nat}

theorem lookupSafe (ok : Valid v m atSlot stored query) :
    Safe v m (lookup atSlot stored query) := by
  obtain ⟨i, x, y, index, left, right, hi, hx, hy, accessible⟩ := ok
  by_cases equal : x = y
  · subst y
    by_cases empty : x = 0
    · subst x
      exact ⟨true, by simp [result, lookup, operand, index, left, right, predicateOK, hi]⟩
    · obtain ⟨l,r,xs,ys,pl,pr,nl,nr,ls,rs⟩ := accessible rfl empty
      exact ⟨xs == ys, by
        simp [result, lookup, operand, index, left, right, predicateOK, hi, hx, empty,
          cmpValue, compareOK, pl, pr, nl, nr, Nat.not_lt.mpr hx, ls, rs]
        rfl⟩
  · exact ⟨false, by simp [result, lookup, operand, index, left, right, predicateOK, hi, hx, hy, equal]⟩

theorem lookupReady (p : Policy) (f : Files) (o : Order) (ok : Valid v m atSlot stored query) :
    Inserts v (run v o (erase (lookup atSlot stored query))) (run v o (lookup atSlot stored query)) ∧
    Ready p (run v o (lookup atSlot stored query)) m f :=
  ⟨insertion .., safety p f o (lookupSafe ok)⟩

-- Render only the syntax of this condition. The names and widths
-- accepted by the lookup renderer are exactly the five scalar slots.
def slotName (a s q : Nat) : Scalar → Option String
  | .load p 8 =>
    if p = a then some "at"
    else if p = s then some "k.ptr"
    else if p = q then some "key.f0.ptr"
    else if p = s+8 then some "k.len"
    else if p = q+8 then some "key.f0.len"
    else none
  | _ => none

def renderTest (name : Scalar → Option String) : Test → Option String
  | .truth x => name x
  | .neg b => do return "!" ++ (← renderTest name b)
  | .eq x y => do return (← name x) ++ " == " ++ (← name y)
  | .both a b => do return (← renderTest name a) ++ " && (" ++ (← renderTest name b) ++ ")"
  | .either a b => do return (← renderTest name a) ++ " || " ++ (← renderTest name b)
  | .cmp l r n => do return "memcmp(" ++ (← name l) ++ ", " ++ (← name r) ++ ", " ++ (← name n) ++ ")"
  | .lookupCompare l r n => do
    return "lookup_compare(" ++ (← name l) ++ ", " ++ (← name r) ++ ", " ++ (← name n) ++ ")"
  | .predicate site i x y t => do
    return "lookup_predicate(" ++ (← name i) ++ ", " ++ toString site ++ ", " ++
      (← name x) ++ ", " ++ (← name y) ++ ", " ++ (← renderTest name t) ++ ")"
  | _ => none

def originalSource :=
  "k.len == key.f0.len && (!k.len || !memcmp(k.ptr, key.f0.ptr, k.len))"

def observedSource :=
  "lookup_predicate(at, 1, k.len, key.f0.len, k.len == key.f0.len) && (" ++
  "lookup_predicate(at, 2, k.len, key.f0.len, !k.len) || " ++
  "lookup_predicate(at, 3, k.len, key.f0.len, !lookup_compare(k.ptr, key.f0.ptr, k.len)))"

-- The symbolic representatives used for rendering are distinct. The
-- same strings hold for every injective binding, proved below.
def renderLookup (original : Bool) : Option String :=
  let t := lookup 16 32 64
  renderTest (slotName 16 32 64) (if original then erase t else t)

theorem matchesObserved : renderLookup false = some observedSource := by decide +kernel
theorem matchesOriginal : renderLookup true = some originalSource := by decide +kernel

theorem matchesSlots (distinct : [atSlot, stored, query, stored+8, query+8].Nodup) :
    renderTest (slotName atSlot stored query) (lookup atSlot stored query) = some observedSource ∧
    renderTest (slotName atSlot stored query) (erase (lookup atSlot stored query)) = some originalSource := by
  simp at distinct
  have a : slotName atSlot stored query (.load atSlot 8) = some "at" := by simp [slotName]
  have x : slotName atSlot stored query (.load (stored+8) 8) = some "k.len" := by
    simp [slotName, show stored+8 ≠ atSlot by omega, show stored+8 ≠ query by omega]
  have y : slotName atSlot stored query (.load (query+8) 8) = some "key.f0.len" := by
    simp [slotName, show query+8 ≠ atSlot by omega, show query+8 ≠ stored by omega,
      show query ≠ stored by omega]
  have l : slotName atSlot stored query (.load stored 8) = some "k.ptr" := by
    simp [slotName, show stored ≠ atSlot by omega]
  have r : slotName atSlot stored query (.load query 8) = some "key.f0.ptr" := by
    simp [slotName, show query ≠ atSlot by omega, show query ≠ stored by omega]
  simp only [lookup, erase, renderTest, a, x, y, l, r]
  exact ⟨matchesObserved, matchesOriginal⟩

run_cmd do
  checkNativeProofAxioms ``lookupSafe
  checkNativeProofAxioms ``lookupReady
  checkNativeProofAxioms ``matchesObserved
  checkNativeProofAxioms ``matchesOriginal
  checkNativeProofAxioms ``matchesSlots

end NativeProof.LocalCTest
