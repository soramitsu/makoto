import HistoryTable

/-!
The projected C search loops use unsigned arithmetic. The loop simulation
checks the increment, the access through the saved cursor, and the early
returns before reusing the checked Core loop results. Array contents are
given by the caller. A missing element or exhausted fuel yields none.
-/
namespace NativeProof.SearchC
open GetAllocation (Bytes)
open SearchRead HistoryTable

inductive Cursor where
  | saved
  | advanced

def Cursor.read (c : Cursor) (i next : Nat) : Nat :=
  match c with
  | .saved => i
  | .advanced => next

structure Program where
  lengthField : Bool
  checkedByte : Bool
  hashInc : Nat
  factor : Nat
  hashAt : Cursor
  divisor : Nat
  remainder : Bool
  equalInc : Nat
  rightAt : Cursor
  mismatch : Bool
  searchInc : Nat
  checkedEntry : Bool
  replyAt : Cursor

def program : Program := @program@

-- All projected calls to mk_i_narrow pass width 64.
def narrow (n : Nat) : Nat :=
  let mask := BitVec.allOnes 64 >>> ((64 - 64 : Nat) &&& 63)
  ((BitVec.ofNat 64 n) &&& mask).toNat

theorem wrapping (n : Nat) : narrow n = n % 2^64 := by
  change ((BitVec.ofNat 64 n) &&& BitVec.allOnes 64).toNat = _
  rw [BitVec.and_allOnes, BitVec.toNat_ofNat]

private theorem exactWord (n : Nat) (fits : n < 2^64) : narrow n = n :=
  (wrapping n).trans (Nat.mod_eq_of_lt fits)

def udivrem (x y : Nat) (remainder : Bool) : Nat :=
  if y = 0 then 0 else if remainder then x % y else x / y

-- Both the byte accessor and bucket access have a remainder fallback.
def position (n i : Nat) : Nat :=
  if i < n then i else i % (n + (decide (n = 0)).toNat)

def size (p : Program) (k : Bytes) : Nat :=
  if p.lengthField then narrow k.length else 0

def load (p : Program) (k : Bytes) (i : Nat) : Option Int :=
  let checked := position (narrow k.length) i
  k[if p.checkedByte then checked else 0]?

theorem access (k : Bytes) (i : Nat) (bound : k.length < 2^64) (inside : i < k.length) :
    load program k i = some k[i] := by
  change k[position (narrow k.length) i]? = _
  rw [exactWord _ bound, position, if_pos inside, List.getElem?_eq_getElem inside]

variable {α : Type}

abbrev Body (α : Type) := Nat → Nat → α → Option (Sum α α)

def drive (inc : Nat) (body : Body α) (limit : Nat) : Nat → Nat → α → Option α
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    if i < limit then
      let next := narrow (i + inc)
      match body i next acc with
      | none => none
      | some (.inl more) => drive inc body limit fuel next more
      | some (.inr result) => some result
    else some acc

-- Compare just the reached steps. An accumulator bound is needed for
-- the hash product and sum, with early exit on mismatch for comparison and on hit for lookup.
private theorem simulate (c core : Body α) (n : Nat) (bound : n < 2^64) (inv : α → Prop)
    (step : ∀ (i : Nat), i < n → ∀ a, inv a →
      c i (i+1) a = core i (i+1) a ∧
      ∀ b, c i (i+1) a = some (.inl b) → inv b)
    (fuel i : Nat) (a : α) (valid : inv a) :
    drive 1 c n fuel i a = SearchExecution.drive 1 core n fuel i a := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ fuel ih =>
    by_cases inside : i < n
    · have fits : i + 1 < 2^64 := by omega
      obtain ⟨eq, keep⟩ := step i inside a valid
      rw [drive, SearchExecution.drive, if_pos inside, if_pos inside,
        SearchExecution.word, if_pos fits]
      simp only [exactWord _ fits, ← eq]
      cases e : c i (i+1) a with
      | none => rfl
      | some r =>
        cases r with
        | inl b => exact ih (i+1) b (keep b e)
        | inr => rfl
    · simp [drive, SearchExecution.drive, inside]

def hashBody (p : Program) (k : Bytes) : Body Nat := fun i next acc => do
  let v9 := narrow (acc * p.factor)
  let v10 ← load p k (p.hashAt.read i next)
  let v11 := narrow v10.toNat
  let v12 := narrow (v9 + v11)
  return .inl (udivrem v12 p.divisor p.remainder)

def hashWith (p : Program) (k : Bytes) :=
  drive p.hashInc (hashBody p k) (size p k) (k.length + 1) 0 0

def hash := hashWith program

private theorem hashStep (k : Bytes) (valid : keyOK k) (i : Nat) (hi : i < k.length)
    (a : Nat) (ha : a < 4) :
    hashBody program k i (i+1) a = SearchExecution.hashBody k i (i+1) a ∧
    ∀ b, hashBody program k i (i+1) a = some (.inl b) → b < 4 := by
  have byte := valid.1 k[i] (List.getElem_mem hi)
  have h1 : a * 3 < 2^64 := by omega
  have h2 : k[i].toNat < 2^64 := by omega
  have h3 : a * 3 + k[i].toNat < 2^64 := by omega
  have runs : hashBody program k i (i+1) a = some (.inl ((a * 3 + k[i].toNat) % 4)) := by
    unfold hashBody
    rw [show program.hashAt = .saved from rfl, Cursor.read, access _ _ valid.2 hi]
    simp only [Option.bind_eq_bind, Option.bind_some, show program.factor = 3 from rfl,
      exactWord _ h1, exactWord _ h2, exactWord _ h3]
    rfl
  rw [runs]
  constructor
  · simp [SearchExecution.hashBody, SearchExecution.word, SearchExecution.widen,
      List.getElem?_eq_getElem hi, h1, h3, byte]
  · intro b eq
    cases eq
    exact Nat.mod_lt _ (by decide)

private theorem measured (k : Bytes) (valid : keyOK k) : size program k = k.length :=
  exactWord _ valid.2

theorem hashed (k : Bytes) (valid : keyOK k) : hash k = some (bucket k).val := by
  rw [hash, hashWith, measured _ valid]
  exact (simulate (hashBody program k) (SearchExecution.hashBody k) k.length valid.2
    (· < 4) (hashStep k valid) _ 0 0 (by decide)).trans
      (SearchExecution.hash_result k valid.1 valid.2)

def sameBody (p : Program) (a b : Bytes) : Body Bool := fun i next _ => do
  let v12 ← load p a i
  let v13 ← load p b (p.rightAt.read i next)
  if v12 ≠ v13 then return .inr p.mismatch else return .inl true

def sameWith (p : Program) (a b : Bytes) :=
  if size p a ≠ size p b then some false else
  drive p.equalInc (sameBody p a b) (size p a) (a.length + 1) 0 true

theorem compared (a b : Bytes) (left : keyOK a) (right : keyOK b) :
    sameWith program a b = SearchExecution.sameKey a b := by
  rw [sameWith, SearchExecution.sameKey, measured _ left, measured _ right]
  split
  · rfl
  · rename_i len
    refine simulate (sameBody program a b) (SearchExecution.sameKeyBody a b)
      a.length left.2 (fun _ => True) ?_ _ 0 true trivial
    intro i hi acc _
    refine ⟨?_, fun _ _ => trivial⟩
    have hj : i < b.length := by omega
    unfold sameBody SearchExecution.sameKeyBody
    rw [show program.rightAt = .saved from rfl, Cursor.read, access _ _ left.2 hi,
        access _ _ right.2 hj, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    rfl

def locateBody (p : Program) (xs : Chain) (k : Bytes) : Body (Option Nat) := fun i next _ => do
  let v9 := position (narrow xs.length) i
  let e ← xs[if p.checkedEntry then v9 else 0]?
  let v10 ← sameWith p e.1 k
  if v10 then return .inr (some (p.replyAt.read i next)) else return .inl none

def locateWith (p : Program) (xs : Chain) (k : Bytes) :=
  drive p.searchInc (locateBody p xs k) (narrow xs.length) (xs.length + 1) 0 none

def locate := locateWith program

theorem located (xs : Chain) (k : Bytes) (bound : xs.length < 2^64)
    (keys : ∀ e ∈ xs, keyOK e.1) (valid : keyOK k) :
    locate xs k = some (find xs k) := by
  rw [locate, locateWith, exactWord _ bound]
  refine Eq.trans ?_ (SearchExecution.locate_result xs k bound (fun e he => (keys e he).2))
  refine simulate (locateBody program xs k) (SearchExecution.locateBody xs k)
    xs.length bound (fun _ => True) ?_ _ 0 none trivial
  intro i hi acc _
  refine ⟨?_, fun _ _ => trivial⟩
  have entry := keys xs[i] (List.getElem_mem hi)
  simp only [locateBody, SearchExecution.locateBody, exactWord _ bound, position, if_pos hi,
    show program.checkedEntry = true from rfl, if_true, List.getElem?_eq_getElem hi,
    Option.bind_eq_bind, Option.bind_some, compared _ _ entry valid]
  rfl

@edits@

private def sample : Chain := [([1], [3]), ([5], [7])]

theorem changedHash :
    hash [2,3] = some 1 ∧
    hashWith zeroLength [2,3] = some 0 ∧
    hashWith firstByte [2,3] = some 0 ∧
    hashWith skipByte [2,3] = some 2 ∧
    hashWith wrongFactor [2,3] = some 3 ∧
    hashWith nextByte [2,3] = some 3 ∧
    hashWith wrongDivisor [2,3] = some 0 ∧
    hashWith quotient [2,3] = some 0 := by decide +kernel

theorem changedComparison :
    sameWith program [2,3] [2,4] = some false ∧
    sameWith skipComparison [2,3] [2,4] = some true ∧
    sameWith overlook [2,3] [2,4] = some true ∧
    sameWith program [2,3] [2,3] = some true ∧
    sameWith shifted [2,3] [2,3] = some false := by decide +kernel

-- The second key collides with the first. Returning the advanced index
-- produces an out-of-range result even though both lookups succeeded.
theorem changedLookup :
    bucket [1] = bucket [5] ∧
    locate sample [5] = some (some 1) ∧
    locateWith skipEntry sample [5] = some none ∧
    locateWith firstEntry sample [5] = some none ∧
    locateWith nextEntry sample [5] = some (some sample.length) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``wrapping
  checkNativeProofAxioms ``access
  checkNativeProofAxioms ``hashed
  checkNativeProofAxioms ``compared
  checkNativeProofAxioms ``located
  checkNativeProofAxioms ``changedHash
  checkNativeProofAxioms ``changedComparison
  checkNativeProofAxioms ``changedLookup

end NativeProof.SearchC
