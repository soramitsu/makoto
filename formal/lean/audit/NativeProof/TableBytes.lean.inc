import TableDrop

/-!
Run the byte mutation without a logical table argument. Read the
selected allocation through its header and decode the live prefix.
This is an eager reconstruction. Search in C may inspect fewer entries.
-/
namespace NativeProof.TableBytes
open GetAllocation (Bytes)
open ByteReserve (Block)
open GrowHeap (Heap)
open TableArena (Blocks Covers)
open BucketLayout (pair)
open HistoryTable (TableState keyOK Sound)
open SearchRead (Chain)
open TableReplay (Input Report)
open TableHistory (Supply Bounded answer)
open TableHeap (Encodes Data)

abbrev Decoder := List UInt8 → Option Bytes

def represents (read : Decoder) (v : Bytes) (d : List UInt8) := read d = some v

def decode (read : Decoder) (raw : List UInt8) : Nat → Option Chain
  | 0 => some []
  | n + 1 => do
    let xs ← decode read raw n
    let .fields a b := DropC.entry false raw n | failure
    let k ← read a
    let v ← read b
    return xs ++ [(k, v)]

def load (read : Decoder) (h : Heap) (b : Block) : Option Chain := do
  if b.len = 0 then return []
  let q ← b.ptr
  let raw ← h q
  guard (b.len ≤ raw.length ∧ b.len % 48 = 0)
  decode read raw (b.len / 48)

variable {h : Heap} {bs : Blocks} {t : TableState} {read : Decoder}

private theorem readPrefix (ok : Covers (pair (represents read)) h bs t) (i : Fin 4)
    (n : Nat) (room : n ≤ (t.buckets i).length) :
    decode read (bs i).bytes n = some ((t.buckets i).take n) := by
  induction n with
  | zero => simp [decode]
  | succ j ih =>
    have hit : j < (t.buckets i).length := room
    obtain ⟨a, b, entry, _, _, key, value⟩ := TableDrop.callbacks ok i j hit
    have inside : j < (TableDrop.fields (bs i)).length := by
      rw [(TableDrop.extent ok i).2]
      exact hit
    rw [List.getElem?_eq_getElem inside, Option.some.injEq] at entry
    simp only [TableDrop.fields, List.getElem_map, List.getElem_range] at entry
    unfold represents at key value
    rw [List.take_succ_eq_append_getElem hit, decode, ih (Nat.le_of_lt hit)]
    simp only [Option.bind_eq_bind, Option.bind_some, entry, key, value]
    rfl

theorem recover (ok : Covers (pair (represents read)) h bs t) (i : Fin 4) :
    load read h (bs i) = some (t.buckets i) := by
  have before := ok.stored i
  by_cases zero : (bs i).len = 0
  · have empty : (t.buckets i).length = 0 := by rw [before.used] at zero; omega
    simp [load, zero, List.length_eq_zero_iff.mp empty]
  · have nonempty : (bs i).bytes.length ≠ 0 := by have := before.valid.1; omega
    obtain ⟨p, ptr, src⟩ := before.owned nonempty
    have replay := readPrefix ok i _ (Nat.le_refl _)
    have count : (bs i).len / 48 = (t.buckets i).length := by simp [before.used]
    have exactSize : (bs i).len % 48 = 0 := by simp [before.used]
    simp [load, zero, ptr, src, guard, exactSize, before.valid.1, count, replay]

def step (read : Decoder) (h : Heap) (bs : Blocks) (k : Bytes) (v : Option Bytes)
    (d : Data) (a : Option Nat) : Option (Heap × Blocks) := do
  let slot ← SearchC.hash k
  if lt : slot < 4 then
    let i : Fin 4 := ⟨slot, lt⟩
    let b := bs i
    let xs ← load read h b
    let (after, last) ← TableHeap.write h b xs (b.bytes.length / 48) k v d a
    return (after, TableArena.install bs i last)
  else failure

theorem same (ok : Covers (pair (represents read)) h bs t) (k : Bytes) (v : Option Bytes)
    (d : Data) (a : Option Nat) (valid : keyOK k) :
    step read h bs k v d a = TableHeap.step h bs t k v d a := by
  have cap (i : Fin 4) : (bs i).bytes.length / 48 = t.capacity i := by
    simp [(ok.stored i).extent]
  simp [step, TableHeap.step, SearchC.hashed _ valid, (SearchRead.bucket k).isLt, recover ok, cap]

def run (read : Decoder) (supply : Supply) (n : Nat) (h : Heap) (bs : Blocks) :
    List Input → Option (Heap × Blocks)
  | [] => some (h, bs)
  | x :: xs => do
    let (mid, next) ← step read h bs x.key x.value (supply n x) (answer n x)
    run read supply (n + 1) mid next xs

theorem replay (supply : Supply) (xs : List Input)
    (keys : ∀ x ∈ xs, keyOK x.key)
    (encoded : ∀ n, ∀ x ∈ xs, Encodes (represents read) x.key x.value (supply n x))
    {n : Nat} (bound : Bounded h n) (sound : Sound t) (ok : Covers (pair (represents read)) h bs t)
    {last : Heap} {blocks : Blocks} {out : TableState} {rs : List Report}
    (ran : TableHistory.run supply n h bs t xs = some (last, blocks, out, rs)) :
    run read supply n h bs xs = some (last, blocks) := by
  induction xs generalizing n h bs t rs with
  | nil =>
    simp only [TableHistory.run, Option.some.injEq, Prod.mk.injEq] at ran
    rw [run, ran.1, ran.2.1]
  | cons x xs ih =>
    have valid := keys x (List.mem_cons_self ..)
    have data (m : Nat) := encoded m x (List.mem_cons_self ..)
    obtain ⟨mid, next, table, _, single, _, good, covers, bounded, _⟩ :=
      TableHistory.sequence _ supply [x] (by simpa) (by simpa) n h bs t bound sound ok
    simp only [TableHistory.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at single
    obtain ⟨r, invoked, ⟨_, _⟩, wrote, ⟨_, _, _, _⟩, eq, result⟩ := single
    simp only [Prod.mk.injEq] at eq result
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := result
    simp only [TableHistory.run, invoked, wrote, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
    obtain ⟨⟨_, _, _, tail⟩, rest, eq⟩ := ran
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    rw [run, same ok _ _ _ _ valid, wrote, Option.bind_eq_bind, Option.bind_some]
    exact ih (fun y hy => keys _ (List.mem_cons_of_mem _ hy))
      (fun m y hy => encoded m _ (List.mem_cons_of_mem _ hy)) bounded good covers rest

theorem from_empty (read : Decoder) (supply : Supply) (xs : List Input)
    (keys : ∀ x ∈ xs, keyOK x.key)
    (encoded : ∀ n, ∀ x ∈ xs, Encodes (represents read) x.key x.value (supply n x))
    (n : Nat) (h : Heap) (bound : Bounded h n) :
    ∃ last blocks out reports,
      run read supply n h TableArena.empty xs = some (last, blocks) ∧
      TableReplay.replay HistoryTable.initial xs = some reports ∧
      reports.foldl (fun _ r => TableReplay.decode r) HistoryTable.initial = out ∧
      Covers (pair (represents read)) last blocks out ∧
      DropC.run DropC.program blocks last = some (h, TableDrop.trace blocks) := by
  obtain ⟨last, blocks, out, reports, ran, done, covers, drop⟩ :=
    TableDrop.from_empty _ supply xs keys encoded n h bound
  rw [TableHistory.execute, FreshC.table_eq, Option.bind_some] at ran
  exact ⟨last, blocks, out, reports, replay supply xs keys encoded bound HistoryTable.initial_sound
    (TableArena.initial _ _) ran, done, TableExit.final_state ran, covers, drop⟩

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``same
  checkNativeProofAxioms ``replay
  checkNativeProofAxioms ``from_empty

end NativeProof.TableBytes
