import TableBytes

/-!
Specialize eager bucket reads to the generated vector layout. A
separate read-only map resolves 64-bit addresses to payload buffers.
Supplying those buffers and proving their lifetimes remain external.
-/
namespace NativeProof.TableABI
open GetAllocation (Bytes)
open GrowHeap (Heap)
open TableHistory (Supply)
open TableReplay (Input)
open TableHeap (Data)
open HistoryTable (keyOK)

abbrev Raw := List UInt8

def word : Nat → Nat → Raw
  | 0, _ => []
  | n+1, x => UInt8.ofNat x :: word n (x / 256)

def little : Raw → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * little xs

private theorem size (n x : Nat) : (word n x).length = n := by
  induction n generalizing x <;> simp [word, *]

theorem roundtrip (n x : Nat) (fit : x < 256 ^ n) : little (word n x) = x := by
  induction n generalizing x with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ fit)).symm
  | succ n ih =>
    have bound : x / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]
      exact fit
    rw [word, little, ih _ bound, UInt8.toNat_ofNat']
    exact Nat.mod_add_div x 256

def pack (p n cap : Nat) := word 8 p ++ (word 8 n ++ word 8 cap)

def read (pool : Heap) (d : Raw) : Option Bytes := do
  guard (d.length = 24)
  let p := little (d.take 8)
  let n := little ((d.drop 8).take 8)
  let cap := little (d.drop 16)
  guard (n ≤ cap ∧ cap ≤ ByteReserve.limit)
  if cap = 0 then return []
  guard (p ≠ 0)
  let raw ← pool p
  guard (raw.length = cap)
  return (raw.take n).map (fun x => (x.toNat : Int))

-- This relation uses only the pointer, length, capacity and backing
-- bytes, with no premise about the result of the decoding function.
def Stored (pool : Heap) (v : Bytes) (d : Raw) :=
  ∃ p n cap, d = pack p n cap ∧ p < 2^64 ∧ n ≤ cap ∧ cap ≤ ByteReserve.limit ∧
    ((cap = 0 ∧ v = []) ∨
     (cap ≠ 0 ∧ p ≠ 0 ∧ ∃ raw, pool p = some raw ∧ raw.length = cap ∧
        v = (raw.take n).map (fun x => (x.toNat : Int))))

theorem decodes {pool : Heap} {v : Bytes} {d : Raw} (stored : Stored pool v d) :
    read pool d = some v ∧ d.length = 24 := by
  obtain ⟨p, n, cap, rfl, fit, room, limit, data⟩ := stored
  have exactSize : (pack p n cap).length = 24 := by simp [pack, size]
  have fitCap : cap < 256^8 := Nat.lt_of_le_of_lt limit (by decide)
  have fitLen : n < 256^8 := Nat.lt_of_le_of_lt room fitCap
  have skip : (pack p n cap).drop 16 = word 8 cap := by
    rw [pack, ← List.append_assoc, List.drop_left' (by simp [size])]
  refine ⟨?_, exactSize⟩
  rw [read, skip]
  simp only [pack, List.take_left' (size 8 p), List.drop_left' (size 8 p),
    List.take_left' (size 8 n), roundtrip 8 p fit, roundtrip 8 n fitLen,
    roundtrip 8 cap fitCap]
  rcases data with ⟨empty, rfl⟩ | ⟨used, live, raw, ptr, bytes, rfl⟩
  · have zero : n = 0 := by omega
    simp [guard, size, zero, empty]
  · simp [guard, size, room, limit, used, live, ptr, bytes]

def Supplied (pool : Heap) (x : Input) (d : Data) :=
  match x.value with
  | none => True
  | some v => Stored pool x.key d.key ∧ Stored pool v d.value

theorem histories (pool : Heap) (supply : Supply) (xs : List Input)
    (keys : ∀ x ∈ xs, keyOK x.key) (data : ∀ n, ∀ x ∈ xs, Supplied pool x (supply n x))
    (n : Nat) (h : Heap) (bound : TableHistory.Bounded h n) :
    ∃ last blocks out reports,
      TableBytes.run (read pool) supply n h TableArena.empty xs = some (last, blocks) ∧
      TableReplay.replay HistoryTable.initial xs = some reports ∧
      reports.foldl (fun _ r => TableReplay.decode r) HistoryTable.initial = out ∧
      TableArena.Covers (BucketLayout.pair (TableBytes.represents (read pool))) last blocks out ∧
      DropC.run DropC.program blocks last = some (h, TableDrop.trace blocks) := by
  apply TableBytes.from_empty _ _ _ keys _ n _ bound
  intro m x mem
  have ok := data m x mem
  unfold Supplied at ok
  cases eq : x.value with
  | none => trivial
  | some v =>
    rw [eq] at ok
    obtain ⟨key, kw⟩ := decodes ok.1
    obtain ⟨value, vw⟩ := decodes ok.2
    exact ⟨key, kw, value, vw⟩

-- A high pointer word, an embedded zero and one unused byte distinguish
-- pointer truncation, copying past length and using a terminator.
private def address := 2^48 + 258
private def backing : Heap := fun q => if q = address then some [97, 0, 98, 99] else none

theorem controls :
    read backing (pack address 3 4) = some [97, 0, 98] ∧
    read backing (pack 258 3 4) = none ∧ read backing (pack address 4 3) = none ∧
    read backing (pack address 3 3) = none ∧ read backing (pack 0 1 1) = none ∧
    read backing (pack 17 0 0) = some [] ∧ read backing (pack 17 1 0) = none ∧
    read backing ((pack address 3 4).take 23) = none ∧
    TableBytes.decode (read backing) (pack address 3 4 ++ pack 0 0 0 ++ [255]) 1 =
      some [([97, 0, 98], [])] ∧
    TableBytes.decode (read backing) (pack address 3 4 ++ pack 0 0 0 ++ [255]) 2 = none := by
  decide +kernel

-- For the recorded sequence, reserve a read-only slot for each
-- supplied byte string. Equal byte strings can share a slot here.
-- This witness exercises decoding, without modeling payload frees.
private def strings := TableReplay.inputs.flatMap fun x => [x.key, x.value.getD []]

private def pool : Heap := fun p => do
  guard (p ≠ 0 ∧ p % 8 = 0)
  let s ← strings[p / 8 - 1]?
  return s.map (fun b => UInt8.ofNat b.toNat)

private def descriptor (v : Bytes) :=
  pack (if v.isEmpty then 0 else 8 * (strings.findIdx (· == v) + 1)) v.length v.length

private def sample : Supply := fun _ x => ⟨descriptor x.key, descriptor (x.value.getD [])⟩

private theorem supplied :
    ∀ n, ∀ x ∈ TableReplay.inputs, TableHeap.Encodes (TableBytes.represents (read pool))
      x.key x.value (sample n x) := by
  have checked : ∀ x ∈ TableReplay.inputs,
      read pool (descriptor x.key) = some x.key ∧
      read pool (descriptor (x.value.getD [])) = some (x.value.getD []) := by decide +kernel
  intro n x mem
  have actual := checked x mem
  cases eq : x.value with
  | none => trivial
  | some v =>
    rw [eq] at actual
    have width (a : Bytes) : (descriptor a).length = 24 := by simp [descriptor, pack, size]
    exact ⟨actual.1, width _, by simpa [TableBytes.represents, sample, eq] using actual.2, width _⟩

theorem observed :
    ∃ last blocks, ∃ name : Fin 4 → Nat,
      TableBytes.run (read pool) sample 0 (fun _ => none) TableArena.empty TableReplay.inputs =
        some (last, blocks) ∧ TableExit.Footprint last blocks ∧
      (∀ i j, name i = name j → i = j) ∧
      DropC.run DropC.program blocks last = some ((fun _ => none),
        [.free (name 0) 48, .free (name 1) 384, .free (name 2) 48, .free (name 3) 48]) := by
  obtain ⟨last, blocks, name, ran, fp, distinct, drop⟩ := TableDrop.observed _ _ supplied
  rw [TableHistory.execute, FreshC.table_eq, Option.bind_some] at ran
  exact ⟨last, blocks, name, TableBytes.replay sample TableReplay.inputs
    (by unfold keyOK; decide +kernel) supplied (fun _ _ => rfl) HistoryTable.initial_sound
      (TableArena.initial _ _) ran, fp, distinct, drop⟩

run_cmd do
  checkNativeProofAxioms ``roundtrip
  checkNativeProofAxioms ``decodes
  checkNativeProofAxioms ``histories
  checkNativeProofAxioms ``controls
  checkNativeProofAxioms ``observed

end NativeProof.TableABI
