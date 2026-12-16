import PayloadBalance
import PayloadLocal

/-!
Compute the mutation and local releases without an input logical table
or an expected report. The live pool supplies both incoming and stored
bytes. Buckets and payloads have separate abstract allocation spaces.
-/
namespace NativeProof.PayloadStep
open GrowHeap (Heap)
open PayloadBalance (view)
open PayloadC (Raw)
open PayloadFlow (Log)
open PayloadPool (Owns current)
open PayloadRead (inventory)
open TableArena (Blocks Covers)
open TableHeap (Data)
open TableReplay (Input)
open TableABI (Stored Supplied)
open HistoryTable (TableState Sound keyOK)
open SearchRead (bucket find)

def arguments (pool : Heap) (x : Input) (d : Data) : Option Input := do
  let k ← TableABI.read pool d.key
  let v ← match x.value with
    | none => some none
    | some _ => (TableABI.read pool d.value).map some
  return ⟨k, v, x.failAt⟩

def inspect (h : Heap) (bs : Blocks) (pool : Heap) (x : Input) (d : Data)
    (a : Option Nat) : Option Log := do
  let slot ← SearchC.hash x.key
  if valid : slot < 4 then
    let b := bs ⟨slot, valid⟩
    let xs ← TableBytes.load (TableABI.read pool) h b
    let pos ← SearchC.locate xs x.key
    let ok := (GrowC.requested xs.length (b.bytes.length / 48) 1 b.ptr a).ok
    PayloadFlow.caller x d (PayloadEdits.entries b) slot pos ok
  else failure

def execute (h : Heap) (bs : Blocks) (pool : Heap) (x : Input) (d : Data) (n : Nat) :
    Option (Heap × Blocks × Log) := do
  let arg ← arguments pool x d
  let a := TableHistory.answer n arg
  let log ← inspect h bs pool arg d a
  let (after, blocks) ← TableBytes.step (TableABI.read pool) h bs arg.key arg.value d a
  return (after, blocks, log)

variable {bank pool h after : Heap} {bs blocks : Blocks} {t : TableState}
  {x : Input} {d : Data} {later : List Raw} {n : Nat}

theorem read (owns : Owns bank pool (inventory bs ++ (PayloadInput.args x d ++ later)))
    (key : Stored bank x.key d.key) (supplied : Supplied bank x d) :
    arguments pool x d = some x := by
  have k := (TableABI.decodes (current owns
    (show d.key ∈ inventory bs ++ (PayloadInput.args x d ++ later) from
      List.mem_append_right _ (List.mem_append_left _ (by
        unfold PayloadInput.args
        split <;> simp))) key)).1
  unfold Supplied at supplied
  cases hv : x.value with
  | none =>
    simp only [arguments, k, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [← hv]
  | some v =>
    rw [hv] at supplied
    have mem : d.value ∈ inventory bs ++ (PayloadInput.args x d ++ later) :=
      List.mem_append_right _ (List.mem_append_left _ (by simp [PayloadInput.args, hv]))
    have data := (TableABI.decodes (current owns mem supplied.2)).1
    simp only [arguments, k, hv, data, Option.map_some, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    rw [← hv]

private theorem success (sound : Sound t) (x : Input) (bs : Blocks) (n : Nat) :
    let i := bucket x.key
    (GrowC.requested (t.buckets i).length (t.capacity i) 1 (bs i).ptr
      (TableHistory.answer n x)).ok =
      (HistoryTable.space (t.buckets i).length (t.capacity i) true (decide (x.failAt = 1))).ok := by
  let i := bucket x.key
  have eq := (GrowC.projection _ _ 1 (bs i).ptr (TableHistory.answer n x)
    (sound.room i) (sound.budget i)).trans (AppendCore.reserve_one _ _ _ (sound.room i) (sound.budget i))
  have denied : (TableHistory.answer n x).isNone = decide (x.failAt = 1) := by
    by_cases e : x.failAt = 1 <;> simp [TableHistory.answer, e]
  rw [denied] at eq
  exact congrArg HistoryTable.Space.ok eq

theorem same (sound : Sound t) (valid : keyOK x.key)
    (before : Covers (BucketLayout.pair (Stored bank)) h bs t)
    (owns : Owns bank pool (inventory bs ++ (PayloadInput.args x d ++ later)))
    (key : Stored bank x.key d.key) (supplied : Supplied bank x d)
    (fresh : ∀ q, TableHistory.answer n x = some q → h q = none)
    (ran : TableHeap.step h bs t x.key x.value d (TableHistory.answer n x) = some (after, blocks)) :
    ∃ l, execute h bs pool x d n = some (after, blocks, l) ∧
      PayloadPredict.next t (view bs) x d = (view blocks, l) := by
  let i := bucket x.key
  have pos := SearchC.located _ x.key (HistoryTable.searchable sound valid).depth (sound.keys _) valid
  have cap (j : Fin 4) : (bs j).bytes.length / 48 = t.capacity j := by simp [(before.stored j).extent]
  have log : inspect h bs pool x d (TableHistory.answer n x) =
      some (PayloadPredict.next t (view bs) x d).2 := by
    simp only [inspect, SearchC.hashed _ valid, Option.bind_eq_bind, Option.bind_some,
      dif_pos (bucket x.key).isLt, Fin.eta, PayloadRead.recover before owns, pos, cap,
      PayloadFlow.projected, success sound x bs n, PayloadPredict.next, view]
  refine ⟨(PayloadPredict.next t (view bs) x d).2, ?_, ?_⟩
  · rw [execute, read owns key supplied]
    simp only [Option.bind_eq_bind, Option.bind_some, log, PayloadRead.same before owns _ _ _ _ valid, ran]
    rfl
  · simp only [TableHeap.step, SearchC.hashed _ valid, Option.bind_eq_bind, Option.bind_some,
      dif_pos (bucket x.key).isLt, Fin.eta, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ran
    obtain ⟨⟨_, last⟩, wrote, eq⟩ := ran
    rw [Prod.mk.injEq] at eq
    rw [← eq.2]
    have change := PayloadLocal.local_edit (before.stored i) supplied fresh pos wrote
    rw [success sound x bs n] at change
    refine Prod.ext ?_ rfl
    funext j
    by_cases hit : j = bucket x.key
    · subst j
      simpa only [PayloadPredict.next, view, TableArena.install, ↓reduceIte] using change.symm
    · simp only [PayloadPredict.next, view, TableArena.install, if_neg hit]

run_cmd do
  checkNativeProofAxioms ``read
  checkNativeProofAxioms ``same

end NativeProof.PayloadStep
