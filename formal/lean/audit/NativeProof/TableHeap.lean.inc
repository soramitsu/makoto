import TableArena
import TableC
import ReplaceBytes
import EraseBytes

/-!
The byte step uses the reached search result and the same allocation
answer as the caller. Only bucket blocks are updated here. The heap
does not interpret pointers contained within a key or payload.
-/
namespace NativeProof.TableHeap
open GetAllocation (Bytes)
open SearchRead (Chain bucket find)
open HistoryTable
open ByteReserve (Block)
open GrowHeap (Heap)
open TableArena (Covers Stable Blocks)
open BucketLayout (Descriptor pair)
open BucketHeap (Holds)

structure Data where
  key : List UInt8
  value : List UInt8

def Encodes (repr : Descriptor) (k : Bytes) (v : Option Bytes) (d : Data) : Prop :=
  match v with
  | none => True
  | some data =>
    repr k d.key ∧ d.key.length = 24 ∧ repr data d.value ∧ d.value.length = 24

def write (h : Heap) (b : Block) (xs : Chain) (cap : Nat) (k : Bytes) (v : Option Bytes)
    (d : Data) (answer : Option Nat) : Option (Heap × Block) := do
  let found ← SearchC.locate xs k
  match found, v with
  | none, none => return (h, b)
  | none, some _ =>
    BucketHeap.write (d.key ++ d.value) h b xs.length (GrowC.requested xs.length cap 1 b.ptr answer)
  | some i, none =>
    let (after, last, _) ← EraseBytes.run h b i
    return (after, last)
  | some i, some _ =>
    let (after, last, _) ← ReplaceBytes.run h b i d.value
    return (after, last)

private theorem live_size {repr : Descriptor} {h : Heap} {b : Block} {xs : Chain} {cap i : Nat}
    (before : Holds (pair repr) h b xs cap) (hit : i < xs.length) : b.bytes.length ≠ 0 := by
  have room := before.valid.1
  rw [before.used] at room
  omega

private theorem local_step (repr : Descriptor) (t : TableState) (h : Heap) (b : Block)
    (k : Bytes) (v : Option Bytes) (d : Data) (answer : Option Nat) (r : TableRun)
    (sound : Sound t) (valid : keyOK k) (encoded : Encodes repr k v d)
    (before : Holds (pair repr) h b (t.buckets (bucket k)) (t.capacity (bucket k)))
    (fresh : ∀ q, answer = some q → h q = none)
    (ran : TableC.invoke t k v answer.isNone = some r) :
    ∃ after last,
      write h b (t.buckets (bucket k)) (t.capacity (bucket k)) k v d answer = some (after, last) ∧
      Holds (pair repr) after last (r.state.buckets (bucket k)) (r.state.capacity (bucket k)) ∧
      Stable h b after last answer ∧ (r.reply = .error () → after = h ∧ last = b) := by
  have slot := (bucket k).isLt
  have search := SearchC.located _ k (searchable sound valid).depth (sound.keys _) valid
  rw [TableC.invoke, DispatchC.control] at ran
  simp only [TableC.resolve, SearchC.hashed k valid, Option.bind_eq_bind, Option.bind_some,
    Nat.mod_eq_of_lt slot, DispatchC.afterHash, if_pos slot, dif_pos slot, Fin.eta, search] at ran
  simp only [write, search, Option.bind_eq_bind, Option.bind_some]
  cases pos : find (t.buckets (bucket k)) k with
  | some i =>
    obtain ⟨hit, _⟩ := SearchRead.found _ _ _ pos
    cases v with
    | none =>
      obtain ⟨actual, after, last, old, wrote, view, ptr, _, _, _, _, _, _, _, frame⟩ :=
        EraseBytes.erase before i hit
      simp only [pos, TableC.resolve, dif_pos slot, Fin.eta, actual, Option.bind_eq_bind,
        Option.bind_some, Option.some.injEq] at ran
      subst r
      refine ⟨after, last, by simp [wrote], ?_, TableArena.in_place (live_size before hit)
        (view.extent.trans before.extent.symm) ptr frame,
        fun bad => nomatch bad⟩
      simpa [MutationExecution.install, TableUpdates.putChain] using view
    | some value =>
      obtain ⟨_, _, arg, width⟩ := encoded
      obtain ⟨actual, after, last, old, wrote, view, _, _, ptr, _, _, frame⟩ :=
        ReplaceBytes.replace _ _ _ _ _ _ _ _ arg width before hit
      simp only [pos, TableC.resolve, dif_pos slot, Fin.eta, actual, Option.bind_eq_bind,
        Option.bind_some, Option.some.injEq] at ran
      subst r
      refine ⟨after, last, by simp [wrote], ?_, TableArena.in_place (live_size before hit)
        (view.extent.trans before.extent.symm) ptr frame,
        fun bad => nomatch bad⟩
      simpa [MutationExecution.install, TableUpdates.putChain] using view
  | none =>
    cases v with
    | none =>
      simp only [pos, TableC.resolve, Option.some.injEq] at ran
      subst r
      exact ⟨h, b, rfl, before, TableArena.unchanged _ _, fun bad => nomatch bad⟩
    | some value =>
      obtain ⟨key, kw, arg, width⟩ := encoded
      have fit : pair repr (k, value) (d.key ++ d.value) :=
        ⟨d.key, d.value, rfl, kw, width, key, arg⟩
      obtain ⟨actual, after, last, wrote, view, ptr, rollback, frame⟩ :=
        BucketHeap.append _ _ _ _ _ _ _ fit (by simp [kw, width]) before answer fresh
      let recpt := GrowC.requested (t.buckets (bucket k)).length (t.capacity (bucket k)) 1 b.ptr answer
      cases ok : (GrowC.requested (t.buckets (bucket k)).length (t.capacity (bucket k)) 1 b.ptr answer).ok with
      | false =>
        obtain ⟨same, eq⟩ := rollback ok
        subst after last
        simp only [pos, TableC.resolve, dif_pos slot, Fin.eta, AppendC.run, actual,
          BucketHeap.finished, Option.pure_def, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          ok, Bool.false_eq_true, if_false, Option.some.injEq] at ran
        subst r
        refine ⟨h, b, wrote, ?_, TableArena.unchanged _ _, fun _ => ⟨rfl, rfl⟩⟩
        simpa [MutationExecution.install, TableUpdates.putChain, BucketHeap.finished, ok] using view
      | true =>
        have cost := (GrowC.projection _ _ 1 b.ptr answer (sound.room (bucket k)) (sound.budget _)).trans
          (AppendCore.reserve_one _ _ _ (sound.room _) (sound.budget _))
        have enough := (space_sound _ _ true answer.isNone (sound.room (bucket k)) (sound.budget _)).2.2.2
        rw [← cost] at enough
        have positive : 0 < recpt.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) (enough ok)
        have safe := TableArena.grown _ _ answer before.extent fresh ptr view.extent frame positive
        simp only [pos, TableC.resolve, dif_pos slot, Fin.eta, AppendC.run, actual,
          BucketHeap.finished, Option.pure_def, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          ok, if_true, Option.some.injEq] at ran
        subst r
        refine ⟨after, last, wrote, ?_, safe, fun bad => nomatch bad⟩
        simpa [MutationExecution.install, TableUpdates.putChain, BucketHeap.finished, ok] using view

-- This executable transition has no expected outcome or snapshot input.
def step (h : Heap) (bs : Blocks) (t : TableState) (k : Bytes) (v : Option Bytes) (d : Data)
    (answer : Option Nat) : Option (Heap × Blocks) := do
  let slot ← SearchC.hash k
  if lt : slot < 4 then
    let i : Fin 4 := ⟨slot, lt⟩
    let (after, last) ← write h (bs i) (t.buckets i) (t.capacity i) k v d answer
    return (after, TableArena.install bs i last)
  else failure

theorem mutation (repr : Descriptor) (t : TableState) (h : Heap) (bs : Blocks)
    (k : Bytes) (v : Option Bytes) (d : Data) (answer : Option Nat) (r : TableRun)
    (sound : Sound t) (valid : keyOK k) (encoded : Encodes repr k v d)
    (before : Covers (pair repr) h bs t)
    (fresh : ∀ q, answer = some q → h q = none)
    (ran : TableC.invoke t k v answer.isNone = some r) :
    ∃ after blocks,
      step h bs t k v d answer = some (after, blocks) ∧
      Covers (pair repr) after blocks r.state ∧
      Stable h (bs (bucket k)) after (blocks (bucket k)) answer ∧
      (∀ j, j ≠ bucket k → blocks j = bs j) ∧
      (r.reply = .error () → after = h ∧ blocks = bs) := by
  obtain ⟨after, last, wrote, view, safe, rollback⟩ :=
    local_step repr t h _ k v d answer r sound valid encoded (before.stored _) fresh ran
  rw [TableC.agrees _ _ _ _ sound valid, ← MutationExecution.agrees _ _ _ _ sound valid] at ran
  have other := MutationExecution.isolated _ _ _ _ sound valid _ ran
  refine ⟨after, TableArena.install bs (bucket k) last, ?_,
    TableArena.update before _ _ view safe other, ?_, ?_, ?_⟩
  · simp [step, SearchC.hashed k valid, (bucket k).isLt, wrote]
  · simpa [TableArena.install] using safe
  · intro j ne
    simp [TableArena.install, ne]
  · intro failed
    obtain ⟨heap, block⟩ := rollback failed
    refine ⟨heap, ?_⟩
    funext i
    by_cases same : i = bucket k <;> simp [TableArena.install, same, block]

run_cmd checkNativeProofAxioms ``mutation

end NativeProof.TableHeap
