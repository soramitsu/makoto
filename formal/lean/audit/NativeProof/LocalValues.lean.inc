import LocalSaved

/-!
A saved value can arrive by an append or by a later replacement.
Use the origin selected before the save, not the current caller's
value, even if the two descriptors happen to contain the same bytes.
-/
namespace NativeProof.LocalValues
open TransferOrigin (Stream locate)
open TransferRange (Sample)
open TransferBytes (bytes Holds)
open ArenaTrace (Groups)
open LocalSaved (slot offset Save prior)
open LocalKeys (Appends)
open TableABI (word little)

def Replaces (ts : Stream) (args : List (Nat × Nat)) : Prop :=
  ∀ (i j : Nat) (ops : List Sample) (op : Sample),
    ts[i]? = some ops → ops[j]? = some op → op.kind = 2 →
      ∃ k v, args[i]? = some (k,v) ∧ op.input = [v]

def FromCaller (calls : Groups) (ts : Stream) (args : List (Nat × Nat))
    (n addr value : Nat) : Prop :=
  ∃ i j ops a key, i < n ∧ args[i]? = some (key,value) ∧
    ts[i]? = some ops ∧ ops[j]? = some a ∧
    ((a.kind = 1 ∧ a.input = [key,value]) ∨ (a.kind = 2 ∧ a.input = [value])) ∧
    Holds (prior calls ts n) addr [value] ∧
    ∀ b : Nat, b < 24 →
      locate calls ts n (addr+b) = some ⟨i,j,b + (if a.kind = 1 then 24 else 0)⟩

variable {ts : Stream} {args : List (Nat × Nat)} {calls : Groups}
  {n i j addr value : Nat} {ops : List Sample} {a : Sample}
  {fs : List PlainTrace.Frame} {stop : List Arena.Event}
  {fields : List (List ArenaFields.Sample)}

-- Reassemble the earlier input's bytes into the exact observed word.
theorem original (small : value < 2^192)
    (held : Holds (prior calls ts n) addr [value]) (earlier : i < n)
    (row : ts[i]? = some ops) (pos : ops[j]? = some a)
    (kind : a.kind = 1 ∨ a.kind = 2)
    (route : ∀ b : Nat, b < 24 →
      locate calls ts n (addr+b) = some ⟨i,j,b + (if a.kind = 1 then 24 else 0)⟩)
    (ranges : TransferTrace.check calls ts = true)
    {key incoming : Nat} (shape : (a.kind = 1 ∧ a.input = [key,incoming]) ∨
      (a.kind = 2 ∧ a.input = [incoming])) : value = incoming := by
  have bounded : incoming < 2^192 := by
    rcases shape with ⟨_, pair⟩ | ⟨_, one⟩
    · exact LocalSaved.bound (j := 1) ranges row pos (by rw [pair]; rfl)
    · exact LocalSaved.bound (j := 0) ranges row pos (by rw [one]; rfl)
  have same : bytes [value] = bytes [incoming] := by
    apply List.ext_getElem?
    intro b
    by_cases lt : b < 24
    · have hit := (held b (by simpa [TransferBytes.size] using lt)).symm
      have first : (ts.take n)[i]? = some ops := by rw [List.getElem?_take_of_lt earlier, row]
      have localIn : TransferImage.localSource a = true := by
        rcases kind with tag | tag <;> simp [TransferImage.localSource, tag]
      simp only [prior, TransferOrigin.project, route b lt, Option.bind_some,
        TransferOrigin.read, Option.bind_eq_bind, first, pos, localIn, ↓reduceIte] at hit
      rw [hit]
      rcases shape with ⟨tag, pair⟩ | ⟨tag, one⟩
      · have size : (bytes [key]).length = 24 := TransferBytes.size _
        have both : bytes [key,incoming] = bytes [key] ++ bytes [incoming] := by
          rw [← List.singleton_append]
          exact List.flatMap_append
        rw [pair, both, tag, if_pos rfl, List.getElem?_append_right (by omega), size, Nat.add_sub_cancel]
      · simp [one, tag]
    · rw [List.getElem?_eq_none (by simpa [TransferBytes.size] using Nat.le_of_not_lt lt),
        List.getElem?_eq_none (by simpa [TransferBytes.size] using Nat.le_of_not_lt lt)]
  have raw : word 24 value = word 24 incoming := by simpa [bytes] using same
  have recovered := congrArg little raw
  rwa [TableABI.roundtrip _ _ small, TableABI.roundtrip _ _ bounded] at recovered

theorem caller (appends : Appends ts args) (replaces : Replaces ts args)
    (ranges : TransferTrace.check calls ts = true)
    (small : value < 2^192) (held : Holds (prior calls ts n) addr [value])
    (uniform : LocalKeyRoute.Uniform ts (locate calls ts n) addr true) :
    FromCaller calls ts args n addr value := by
  have data := held 0 (by simp [TransferBytes.size])
  rw [Nat.add_zero, List.getElem?_eq_getElem (by simp [TransferBytes.size])] at data
  obtain ⟨x, _, _, located, earlier, _⟩ := TransferOrigin.origin data
  obtain ⟨i, j, ops, a, row, pos, kind, route⟩ := uniform (by rw [located]; simp)
  cases Option.some.inj (located.symm.trans (route 0 (by decide)))
  have old : i < n := earlier
  rcases kind with append | ⟨_, replace⟩
  · obtain ⟨key, incoming, arg, pair⟩ := appends i j ops a row pos append
    have eq := original small held old row pos (.inl append) route ranges (.inl ⟨append, pair⟩)
    subst incoming
    exact ⟨i, j, ops, a, key, old, arg, row, pos, .inl ⟨append, pair⟩, held, route⟩
  · obtain ⟨key, incoming, arg, one⟩ := replaces i j ops a row pos replace
    have eq := original (key := key) small held old row pos (.inr replace) route ranges (.inr ⟨replace, one⟩)
    subst incoming
    exact ⟨i, j, ops, a, key, old, arg, row, pos, .inr ⟨replace, one⟩, held, route⟩

-- Every save in the log is the first transfer of its call. There is
-- always a value descriptor, even if its payload has no allocation.
def All (calls : Groups) (ts : Stream) (args : List (Nat × Nat)) : Prop :=
  ∀ (n k : Nat) (ops : List Sample) (a : Sample),
    ts[n]? = some ops → ops[k]? = some a → Save a.kind →
      k = 0 ∧ ∃ value, a.output[slot a.kind]? = some value ∧
        FromCaller calls ts args n (a.src + offset a.kind) value

theorem all (appends : Appends ts args) (replaces : Replaces ts args)
    (searches : PlainTrace.check Arena.empty PlainPlan.rows calls fs = true)
    (ranges : TransferTrace.check calls ts = true)
    (images : TransferImage.Verified calls stop ts fields)
    (physical : TransferPhysical.Verified calls stop ts fields) : All calls ts args := by
  obtain ⟨_, _, done, _⟩ := images
  have fits : TransferFits.Fits Arena.empty [] := by simp [TransferFits.Fits]
  have ordered := TransferSequence.series Arena.initial fits ranges TransferSequence.grid done
  intro n k ops a atCall atOp save
  obtain ⟨first, eq, value, field, held, uniform⟩ :=
    LocalSaved.saved ordered searches ranges physical atCall atOp save
  have small := LocalSaved.bound ranges atCall atOp (eq ▸ field)
  exact ⟨first, value, field, caller appends replaces ranges small held uniform⟩

def Verified (calls : Groups) (ts : Stream) (args : List (Nat × Nat)) : Prop :=
  ∀ (n : Nat) (ops : List Sample) (a : Sample) (value : Nat),
    ts[n]? = some ops → ops[0]? = some a → (a.kind = 3 ∨ a.kind = 5) →
    a.output[if a.kind = 3 then 1 else 0]? = some value →
      FromCaller calls ts args n (a.src + (if a.kind = 3 then 24 else 0)) value

theorem verify (appends : Appends ts args) (replaces : Replaces ts args)
    (searches : PlainTrace.check Arena.empty PlainPlan.rows calls fs = true)
    (ranges : TransferTrace.check calls ts = true)
    (images : TransferImage.Verified calls stop ts fields)
    (physical : TransferPhysical.Verified calls stop ts fields) : Verified calls ts args := by
  intro n ops a value row pos tag field
  obtain ⟨_, old, same, result⟩ :=
    all appends replaces searches ranges images physical n 0 ops a row pos tag
  cases Option.some.inj (same.symm.trans field)
  exact result

run_cmd do
  checkNativeProofAxioms ``original
  checkNativeProofAxioms ``caller
  checkNativeProofAxioms ``all
  checkNativeProofAxioms ``verify

end NativeProof.LocalValues
