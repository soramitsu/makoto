import DropC
import TableExit

/-!
Relate the descriptor callbacks to the final live chains. The heap
here contains the bucket buffers and unrelated allocations. Releasing
payload owners inside a descriptor callback is a separate obligation.
-/
namespace NativeProof.TableDrop
open ByteReserve (Block Word)
open GrowHeap (Heap live retire owns)
open TableArena (Blocks Covers)
open BucketLayout (Descriptor pair)
open HistoryTable (TableState keyOK)
open DropC (program Event entry visit walk)

def fields (b : Block) : List Event :=
  (List.range (b.len / 48)).map (entry false b.bytes)

def events (b : Block) : List Event :=
  fields b ++ match live b with
    | none => []
    | some q => [.free q b.bytes.length]

def trace (bs : Blocks) := (DropC.indices program).flatMap (fun i => events (bs i))

variable {h : Heap} {bs : Blocks} {t : TableState} {repr : Descriptor}

theorem extent (ok : Covers (pair repr) h bs t) (i : Fin 4) :
    ((BitVec.ofNat 64 (t.capacity i) * 48 : Word).toNat = (bs i).bytes.length) ∧
    (fields (bs i)).length = (t.buckets i).length := by
  have size := (ok.stored i).extent
  have cap := (ok.stored i).valid.2.1
  rw [size] at cap
  unfold ByteReserve.limit at cap
  have small : t.capacity i < 2 ^ 64 := by omega
  have room : t.capacity i * 48 < 2 ^ 64 := by omega
  constructor
  · rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, size]
    exact Nat.mod_eq_of_lt room
  · simp [fields, (ok.stored i).used]

-- The two arguments to the nested drops are precisely the descriptors
-- of this live entry. A shortened suffix cannot be visited.
theorem callbacks (ok : Covers (pair repr) h bs t) (i : Fin 4) (j : Nat)
    (hit : j < (t.buckets i).length) :
    ∃ a b, (fields (bs i))[j]? = some (.fields a b) ∧ a.length = 24 ∧ b.length = 24 ∧
      repr (t.buckets i)[j].1 a ∧ repr (t.buckets i)[j].2 b := by
  obtain ⟨l, part, r, spare, data, start, _, _, _, ⟨a, b, eq, ka, vb, key, value⟩, _⟩ :=
    BucketLayout.split_at (ok.stored i) j hit
  refine ⟨a, b, ?_, ka, vb, key, value⟩
  have inside : j < (fields (bs i)).length := by rw [(extent ok i).2]; exact hit
  rw [List.getElem?_eq_getElem inside]
  simp only [fields, List.getElem_map, List.getElem_range]
  have tail : (bs i).bytes.drop (j * 48) = a ++ b ++ (r ++ spare) := by
    rw [data, eq, ← start, List.append_assoc, List.append_assoc, List.drop_left]
  simp only [entry, tail, List.append_assoc, List.take_left' ka, List.drop_left' ka,
    List.take_left' vb, Bool.false_eq_true, ↓reduceIte]

private theorem bucket (h : Heap) (b : Block) (valid : b.valid) (owned : owns h b) :
    visit program h b = some (retire h b, events b) := by
  by_cases empty : b.bytes.length = 0
  · have len : b.len = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans valid.1 (Nat.le_of_eq empty))
    simp [visit, program, empty, len, retire, live, events, fields]
  · obtain ⟨q, ptr, raw⟩ := owned empty
    simp [visit, program, empty, ptr, raw, guard, valid.1, retire, live, events, fields]
    rfl

def Clears (bs : Blocks) (ids : List (Fin 4)) (h after : Heap) :=
  (∀ i ∈ ids, ∀ p, live (bs i) = some p → after p = none) ∧
  (∀ p, (∀ i ∈ ids, live (bs i) ≠ some p) → after p = h p)

private theorem elsewhere (h : Heap) (b : Block) (p : Nat) (ne : live b ≠ some p) :
    retire h b p = h p := by
  cases eq : live b with
  | none => simp [retire, eq]
  | some q =>
    have diff : p ≠ q := by rintro rfl; contradiction
    simp [retire, eq, GrowHeap.put, diff]

private theorem sweep (ok : Covers (pair repr) h bs t)
    (ids : List (Fin 4)) (unique : ids.Nodup) (now : Heap)
    (remaining : ∀ i ∈ ids, owns now (bs i)) :
    ∃ after, walk program bs now ids = some (after, ids.flatMap (fun i => events (bs i))) ∧
      Clears bs ids now after := by
  induction ids generalizing now with
  | nil => exact ⟨now, rfl, by simp [Clears]⟩
  | cons i ids ih =>
    obtain ⟨unused, rest⟩ := List.nodup_cons.mp unique
    have here := remaining i (List.mem_cons_self ..)
    have disjoint (j : Fin 4) (mem : j ∈ ids) (p : Nat) (hit : live (bs j) = some p) :
        live (bs i) ≠ some p := fun e => unused ((ok.separate j i p hit e) ▸ mem)
    have next : ∀ j ∈ ids, owns (retire now (bs i)) (bs j) := by
      intro j mem pos
      obtain ⟨p, ptr, src⟩ := remaining j (List.mem_cons_of_mem _ mem) pos
      exact ⟨p, ptr, (elsewhere now _ p (disjoint j mem p (by rw [live, if_neg pos, ptr]))).trans src⟩
    obtain ⟨after, done, gone, frame⟩ := ih rest _ next
    refine ⟨after, ?_, ?_, ?_⟩
    · simp [walk, bucket now (bs i) (ok.stored i).valid here, done]
    · intro j mem p hit
      rcases List.mem_cons.mp mem with eq | tail
      · subst j
        rw [frame p (fun k hk e => disjoint k hk p e hit)]
        simp [retire, hit, GrowHeap.put]
      · exact gone j tail p hit
    · intro p outside
      rw [frame p (fun j mem => outside j (List.mem_cons_of_mem i mem))]
      exact elsewhere now _ p (outside _ (List.mem_cons_self ..))

theorem cleanup (ok : Covers (pair repr) h bs t) :
    ∃ after, DropC.run program bs h = some (after, trace bs) ∧
      (∀ i p, live (bs i) = some p → after p = none) ∧
      (∀ p, (∀ i, live (bs i) ≠ some p) → after p = h p) := by
  have once : (DropC.indices program).Nodup := by decide
  have all : ∀ i : Fin 4, i ∈ DropC.indices program := by decide
  obtain ⟨after, done, gone, frame⟩ := sweep ok _ once h (fun i _ => (ok.stored i).owned)
  exact ⟨after, done, fun i => gone i (all i), fun p hp => frame p (fun i _ => hp i)⟩

theorem from_empty (repr : Descriptor) (supply : TableHistory.Supply) (xs : List TableReplay.Input)
    (keys : ∀ x ∈ xs, keyOK x.key)
    (encoded : ∀ n, ∀ x ∈ xs, TableHeap.Encodes repr x.key x.value (supply n x))
    (n : Nat) (h : Heap) (bound : TableHistory.Bounded h n) :
    ∃ last blocks out reports,
      TableHistory.execute supply n h xs = some (last, blocks, out, reports) ∧
      TableReplay.replay HistoryTable.initial xs = some reports ∧ Covers (pair repr) last blocks out ∧
      DropC.run program blocks last = some (h, trace blocks) := by
  obtain ⟨last, blocks, out, reports, ran, replay, _, ok, initial, accounted⟩ :=
    TableHistory.from_empty repr supply xs keys encoded n h bound
  obtain ⟨after, done, gone, frame⟩ := cleanup ok
  have eq : after = h := by
    funext p
    by_cases used : h p ≠ none
    · obtain ⟨old, outside⟩ := initial p used
      exact (frame p outside).trans old
    · have absent : h p = none := Decidable.byContradiction used
      by_cases hit : ∃ i, live (blocks i) = some p
      · obtain ⟨i, eq⟩ := hit
        exact (gone i p eq).trans absent.symm
      · have none : last p = none := Decidable.byContradiction (fun liveHere =>
          ((accounted p).mp liveHere).elim used hit)
        exact (frame p (fun i e => hit ⟨i, e⟩)).trans (none.trans absent.symm)
  exact ⟨last, blocks, out, reports, ran, replay, ok, eq ▸ done⟩

-- After the last removal all four lengths are zero. Observe only
-- the releases, in array order, including the enlarged second bucket.
def Final (supply : TableHistory.Supply) : Prop :=
  ∃ last blocks, ∃ name : Fin 4 → Nat,
    TableHistory.execute supply 0 (fun _ => none) TableReplay.inputs =
      some (last, blocks, TableReplay.decode TableReplay.r35, TableReplay.reports) ∧
    TableExit.Footprint last blocks ∧ (∀ i j, name i = name j → i = j) ∧
    DropC.run program blocks last = some ((fun _ => none),
      [.free (name 0) 48, .free (name 1) 384, .free (name 2) 48, .free (name 3) 48])

theorem observed (repr : Descriptor) (supply : TableHistory.Supply)
    (encoded : ∀ n, ∀ x ∈ TableReplay.inputs, TableHeap.Encodes repr x.key x.value (supply n x)) :
    Final supply := by
  obtain ⟨last, blocks, exec, fp⟩ := TableExit.observed repr supply encoded
  obtain ⟨h, bs, _, _, run, _, _, drop⟩ :=
    from_empty repr supply TableReplay.inputs (by unfold keyOK; decide +kernel) encoded
      0 (fun _ => none) (fun _ _ => rfl)
  rw [exec, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at run
  obtain ⟨eh, eb, _⟩ := run
  subst h bs
  obtain ⟨name, unique, buffers, _⟩ := id fp
  refine ⟨last, blocks, name, exec, fp, unique, ?_⟩
  · have each (i : Fin 4) : events (blocks i) = [.free (name i) (TableExit.width i)] := by
      obtain ⟨atId, _, empty, size⟩ := buffers i
      simp [events, fields, empty, atId, size]
    rw [drop, trace, DropC.order]
    simp only [List.flatMap_cons, List.flatMap_nil, each]
    rfl

theorem sample : Final TableExit.sample := observed _ _ TableExit.sample_encoded

run_cmd do
  checkNativeProofAxioms ``extent
  checkNativeProofAxioms ``callbacks
  checkNativeProofAxioms ``cleanup
  checkNativeProofAxioms ``from_empty
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``sample

end NativeProof.TableDrop
