import SearchExecution
import audit.NativeProof.WideReserve

/-!
Table operations in terms of the checked search loops. Membership in the
selected chain is insufficient by itself. The specification folds chains
in order, with later insertions taking priority. The executable search stops
at the first match. Relate these observations under placement and uniqueness.
-/
namespace NativeProof.TableUpdates
open GetAllocation SearchRead SearchExecution

def chainValid (slot : Fin 4) : Chain → Prop
  | [] => True
  | e :: xs => bucket e.1 = slot ∧ first xs e.1 = none ∧ chainValid slot xs

def valid (b : Buckets) : Prop := ∀ slot, chainValid slot (b slot)

def entries (xs : Chain) (k : Bytes) (base : Option Bytes) : Option Bytes :=
  xs.foldl (fun v e => if e.1 = k then some e.2 else v) base

def view (b : Buckets) (k : Bytes) : Option Bytes :=
  entries (b 3) k (entries (b 2) k (entries (b 1) k (entries (b 0) k none)))

private theorem cons_first (e : Bytes × Bytes) (xs : Chain) (k : Bytes) :
    first (e :: xs) k = if e.1 = k then some e.2 else first xs k := by
  by_cases h : e.1 = k <;> simp [first, h]

private theorem empty_fold (xs : Chain) (k : Bytes) (base : Option Bytes)
    (absent : first xs k = none) : entries xs k base = base := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [cons_first] at absent
    by_cases h : e.1 = k
    · simp [h] at absent
    · simp [h] at absent
      simpa [entries, h] using ih absent

theorem chain_fold (xs : Chain) (i : Fin 4) (good : chainValid i xs) (k : Bytes)
    (base : Option Bytes) :
    entries xs k base = if bucket k = i then (first xs k).or base else base := by
  induction xs with
  | nil => simp [entries, first]
  | cons e xs ih =>
    obtain ⟨atSlot, unique, tail⟩ := good
    have step : entries (e :: xs) k base =
        entries xs k (if e.1 = k then some e.2 else base) := rfl
    rw [step, cons_first]
    by_cases h : e.1 = k
    · subst k
      simp [empty_fold xs e.1 _ unique, atSlot]
    · simp [h, ih tail]

theorem view_eq (b : Buckets) (good : valid b) (k : Bytes) :
    view b k = first (b (bucket k)) k := by
  unfold view
  rw [chain_fold _ _ (good 3), chain_fold _ _ (good 2), chain_fold _ _ (good 1),
      chain_fold _ _ (good 0)]
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases cases4 (bucket k) with h | h | h | h <;> simp [h]

structure Searchable (b : Buckets) (k : Bytes) : Prop where
  bytes : ∀ x ∈ k, 0 ≤ x ∧ x ≤ 255
  key : k.length < 2 ^ 64
  depth : (b (bucket k)).length < 2 ^ 64
  keys : ∀ e ∈ b (bucket k), e.1.length < 2 ^ 64

theorem read_view (b : Buckets) (k : Bytes) (good : valid b) (fits : Searchable b k) :
    lookup b k = some (view b k) := by
  rw [view_eq _ good, lookup_result _ _ fits.bytes fits.key fits.depth fits.keys]

theorem read_reply (b : Buckets) (fallback k : Bytes) (good : valid b) (fits : Searchable b k)
    (values : ∀ e ∈ b (bucket k), e.2.length < 2 ^ 64) (a : ReadReserve.Answers)
    (r : ReadReserve.Observation) :
    (∃ x y, ReadReserve.execute (table b fallback) k a x y = some r) ↔
      predicted k (view b k) a = r := by
  rw [read_result b fallback k a r fits.bytes fits.key fits.depth fits.keys values,
      read_view _ _ good fits]
  simp

-- The sequential insertion and removal primitives preserve order. A hit
-- changes the stored value in place and keeps the original key.
def patch (xs : Chain) (k : Bytes) (v : Option Bytes) (atIndex : Option Nat) : Chain :=
  match atIndex, v with
  | none, none => xs
  | none, some data => xs ++ [(k, data)]
  | some i, some data => xs.modify i (fun e => (e.1, data))
  | some i, none => xs.eraseIdx i

def change (xs : Chain) (k : Bytes) (v : Option Bytes) := patch xs k v (find xs k)

private theorem step_change (e : Bytes × Bytes) (xs : Chain) (k : Bytes) (v : Option Bytes) :
    change (e :: xs) k v =
      if e.1 = k then (match v with | none => xs | some data => (e.1, data) :: xs)
      else e :: change xs k v := by
  by_cases h : e.1 = k <;> cases v <;> cases pos : find xs k <;>
    simp [change, find, equalIff, h, pos, patch, List.modify]

theorem change_chain (xs : Chain) (k : Bytes) (v : Option Bytes) (good : chainValid (bucket k) xs) :
    chainValid (bucket k) (change xs k v) ∧
    ∀ q, first (change xs k v) q = if q = k then v else first xs q := by
  induction xs with
  | nil =>
    cases v <;> simp [change, patch, find, chainValid, first, eq_comm]
  | cons e xs ih =>
    obtain ⟨placed, unique, tail⟩ := good
    obtain ⟨kept, observe⟩ := ih tail
    rw [step_change]
    by_cases h : e.1 = k
    · subst k
      rw [if_pos rfl]
      cases v with
      | none =>
        refine ⟨tail, fun q => ?_⟩
        by_cases eq : q = e.1
        · simp [eq, unique]
        · simp [cons_first, eq, Ne.symm eq]
      | some data =>
        refine ⟨⟨rfl, unique, tail⟩, fun q => ?_⟩
        by_cases eq : q = e.1
        · simp [eq, cons_first]
        · simp [cons_first, eq, Ne.symm eq]
    · rw [if_neg h]
      refine ⟨⟨placed, by simp [observe, h, unique], kept⟩, fun q => ?_⟩
      by_cases eq : q = k <;> simp [cons_first, observe, eq, h]

def empty : Buckets := fun _ => []

theorem empty_valid : valid empty := fun _ => trivial

def putChain (b : Buckets) (slot : Fin 4) (xs : Chain) : Buckets :=
  fun i => if i = slot then xs else b i

def updated (b : Buckets) (k : Bytes) (v : Option Bytes) :=
  putChain b (bucket k) (change (b (bucket k)) k v)

theorem update_law (b : Buckets) (k : Bytes) (v : Option Bytes) (good : valid b) :
    valid (updated b k v) ∧ ∀ q, view (updated b k v) q = if q = k then v else view b q := by
  obtain ⟨kept, observe⟩ := change_chain _ k v (good (bucket k))
  have after : valid (updated b k v) := by
    intro i
    by_cases h : i = bucket k
    · simpa [updated, putChain, h] using kept
    · simpa [updated, putChain, h] using good i
  refine ⟨after, fun q => ?_⟩
  rw [view_eq _ after, view_eq _ good]
  by_cases eq : q = k
  · simp [updated, putChain, eq, observe]
  · by_cases same : bucket q = bucket k <;> simp [updated, putChain, eq, same, observe]

abbrev Result := Buckets × Except Unit (Option Bytes)

-- Only appending on a miss needs a reserve decision. Failure to execute
-- an index or arithmetic operation is distinct from an allocation refusal.
def write (b : Buckets) (k : Bytes) (v : Option Bytes) (space : Bool) : Option Result := do
  let i ← hash k
  if h : i < 4 then
    let slot : Fin 4 := ⟨i, h⟩
    let xs := b slot
    let pos ← locate xs k
    let next := putChain b slot (patch xs k v pos)
    match pos with
    | some j =>
      let e ← xs[j]?
      return (next, .ok (some e.2))
    | none =>
      if v.isSome && !space then return (b, .error ())
      else return (next, .ok none)
  else failure

def refused (old v : Option Bytes) (space : Bool) := old.isNone && v.isSome && !space

theorem write_result (b : Buckets) (k : Bytes) (v : Option Bytes) (space : Bool)
    (good : valid b) (fits : Searchable b k) :
    write b k v space = some (if refused (view b k) v space then (b, .error ())
      else (updated b k v, .ok (view b k))) := by
  simp only [write, hash_result _ fits.bytes fits.key, Option.bind_eq_bind, Option.bind_some,
    dif_pos (bucket k).isLt, Fin.eta, locate_result _ _ fits.depth fits.keys, view_eq _ good,
    updated, change]
  cases pos : find (b (bucket k)) k with
  | none =>
    have absent : first (b (bucket k)) k = none := by simpa [first] using (miss _ _).mp pos
    cases v <;> cases space <;> simp [absent, refused]
  | some i =>
    obtain ⟨hi, _, earliest, _⟩ := found _ _ _ pos
    simp [List.getElem?_eq_getElem hi, earliest, refused]

-- Replaying the previous value after one successful write restores every
-- lookup. It need not restore the iteration order after a removal.
theorem restore_view (b : Buckets) (k : Bytes) (v : Option Bytes) (good : valid b) :
    let changed := updated b k v
    let restored := updated changed k (view b k)
    valid restored ∧ view restored = view b := by
  obtain ⟨good', now⟩ := update_law b k v good
  obtain ⟨good'', again⟩ := update_law _ k (view b k) good'
  refine ⟨good'', funext (fun q => ?_)⟩
  rw [again, now]
  by_cases h : q = k <;> simp [h]

theorem wrote (b next : Buckets) (k : Bytes) (v old : Option Bytes) (space : Bool)
    (good : valid b) (fits : Searchable b k) (done : write b k v space = some (next, .ok old)) :
    next = updated b k v ∧ old = view b k := by
  rw [write_result _ _ _ _ good fits] at done
  split at done <;> simp at done
  exact ⟨done.1.symm, done.2.symm⟩

theorem undo_reads (b now after : Buckets) (k q : Bytes) (v old removed : Option Bytes)
    (space retry : Bool) (good : valid b) (start : Searchable b k) (later : Searchable now k)
    (query : Searchable after q) (did : write b k v space = some (now, .ok old))
    (undid : write now k old retry = some (after, .ok removed)) :
    removed = v ∧ valid after ∧ lookup after q = some (view b q) := by
  obtain ⟨rfl, rfl⟩ := wrote _ _ _ _ _ _ good start did
  obtain ⟨kept, changed⟩ := update_law b k v good
  obtain ⟨rfl, rfl⟩ := wrote _ _ _ _ _ _ kept later undid
  obtain ⟨ok, restored⟩ := restore_view b k v good
  exact ⟨by simp [changed], ok, by rw [read_view _ _ ok query, restored]⟩

open ByteReserve (Word)
open WideReserve (slots reserve)

-- A fresh entry for the linked table is two 24-byte vector headers.
-- The length here is the actual length of the selected chain.
theorem append_result (b : Buckets) (k data : Bytes) (len cap : Word) (granted : Bool)
    (good : valid b) (fits : Searchable b k) (missing : view b k = none)
    (actual : (b (bucket k)).length = len.toNat)
    (room : len ≤ cap) (limit : cap.toNat ≤ slots 48) :
    let r := reserve len cap 1 48 granted
    let next := updated b k (some data)
    (r.ok = false → write b k (some data) r.ok = some (b, .error ()) ∧ r.state = cap.toNat) ∧
    (r.ok = true → write b k (some data) r.ok = some (next, .ok none) ∧
      (next (bucket k)).length = len.toNat + 1 ∧
      (next (bucket k)).length ≤ r.state ∧
      (len * 48).toNat + 48 ≤ r.state * 48 ∧ r.state * 48 ≤ ByteReserve.limit) := by
  have pos : find (b (bucket k)) k = none := by
    rw [view_eq _ good] at missing
    cases h : find (b (bucket k)) k with
    | none => rfl
    | some i =>
      obtain ⟨_, _, result, _⟩ := found _ _ _ h
      rw [result] at missing
      contradiction
  have size : (updated b k (some data) (bucket k)).length = len.toNat + 1 := by
    simp [updated, putChain, change, pos, patch, actual]
  have budget : cap.toNat ≤ slots (48 : Word).toNat := limit
  have bounds := WideReserve.capacity (n := 1) room (by decide : (48 : Word) ≠ 0) budget granted
  constructor
  · intro failed
    exact ⟨by rw [write_result _ _ _ _ good fits, missing, failed]; rfl, bounds.2.2 failed⟩
  · intro ok
    obtain ⟨_, _, _, bytes, maxBytes⟩ := WideReserve.appendSafe room (by decide) budget granted ok
    exact ⟨by rw [write_result _ _ _ _ good fits, missing, ok]; rfl, size,
      by rw [size]; exact bounds.2.1 ok, bytes, maxBytes⟩

-- Both table invariants are necessary. In one case the key is in another
-- bucket. In the other the first and the final occurrence have different values.
theorem misplaced :
    let b : Buckets := fun i => if i = 1 then [([], [7])] else []
    lookup b [] = some none ∧ view b [] = some [7] := by decide +kernel

theorem shadowed :
    let b : Buckets := fun i => if i = 0 then [([], [7]), ([], [9])] else []
    lookup b [] = some (some [7]) ∧ view b [] = some [9] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``chain_fold
  checkNativeProofAxioms ``view_eq
  checkNativeProofAxioms ``read_view
  checkNativeProofAxioms ``read_reply
  checkNativeProofAxioms ``change_chain
  checkNativeProofAxioms ``empty_valid
  checkNativeProofAxioms ``update_law
  checkNativeProofAxioms ``write_result
  checkNativeProofAxioms ``restore_view
  checkNativeProofAxioms ``wrote
  checkNativeProofAxioms ``undo_reads
  checkNativeProofAxioms ``append_result
  checkNativeProofAxioms ``misplaced
  checkNativeProofAxioms ``shadowed

end NativeProof.TableUpdates
