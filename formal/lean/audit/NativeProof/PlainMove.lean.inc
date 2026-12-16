import PlainEdit

/-!
Transport a direct call to a second bucket heap carrying ordinary
descriptors. The two runs may have different bucket names. Their
physical payload addresses need only be distinct during this call.
Spare capacity may contain stale bytes, which are never parsed.
-/
namespace NativeProof.PlainMove
open PlainEdit (ValidImage translate entry chains arguments log)
open PayloadCall (State Valid)
open PayloadC (Raw)
open PayloadPool (names)
open PayloadBalance (view)
open PayloadRead (inventory)
open PayloadEdits (entries)
open PayloadInput (args)
open TableReplay (Input capture)
open TableABI (Stored Supplied)
open TableHistory (Bounded)
open TableHeap (Data)
open TableArena (Blocks Covers)
open BucketHeap (Encoding)
open BucketLayout (pair)
open HistoryTable (TableState keyOK)
open GrowHeap (Heap live)

-- Structural conditions alone. The bytes representing the keys and
-- values are recovered from the original table and the pointer map.
structure Shape (h : Heap) (bs : Blocks) (t : TableState) : Prop where
  valid : ∀ i, (bs i).valid
  owned : ∀ i, GrowHeap.owns h (bs i)
  extent : ∀ i, (bs i).bytes.length = t.capacity i * 48
  used : ∀ i, (bs i).len = (t.buckets i).length * 48
  separate : ∀ i j p, live (bs i) = some p → live (bs j) = some p → i = j

variable {bank physical h : Heap} {base : Nat → Nat} {src bs : Blocks} {t : TableState}
  {x : Input} {d : Data} {s : State} {m n : Nat} {more later : List Raw}

theorem shape {fits : BucketHeap.Layout} (ok : Covers fits h bs t) : Shape h bs t :=
  ⟨fun i => (ok.stored i).valid, fun i => (ok.stored i).owned,
    fun i => (ok.stored i).extent, fun i => (ok.stored i).used, ok.separate⟩

theorem contents (layout : view bs = chains base (view src)) :
    inventory bs = (inventory src).map (translate base) := by
  rw [PayloadBalance.inventory_eq, PayloadBalance.inventory_eq, layout]
  unfold PayloadBalance.flatten
  induction DropC.indices DropC.program with
  | nil => rfl
  | cons i ids ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
    exact congrArg (· ++ _) (PlainEdit.fields base (view src i))

private theorem at_slot (b : ByteReserve.Block) (i : Nat) (a v : Raw)
    (found : (entries b)[i]? = some (a, v)) :
    b.bytes.take ((i+1)*48) = b.bytes.take (i*48) ++ (a ++ v) := by
  change ((List.range (b.len / 48)).map fun j =>
    ((b.bytes.drop (j*48)).take 24, ((b.bytes.drop (j*48)).drop 24).take 24))[i]? =
    some (a, v) at found
  rw [List.getElem?_map] at found
  obtain ⟨j, index, eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨bound, val⟩ := List.getElem?_eq_some_iff.mp index
  rw [List.getElem_range] at val
  subst j
  rw [Prod.mk.injEq] at eq
  rw [Nat.add_mul, Nat.one_mul, List.take_add, ← eq.1, ← eq.2]
  exact congrArg (b.bytes.take (i*48) ++ ·) (List.take_add (i := 24) (j := 24))

private theorem selected {i : Fin 4} {j : Nat} {e : PayloadEdits.Pair}
    (atEntry : (entries (src i))[j]? = some e) :
    e.1 ∈ inventory src ++ more ∧ e.2 ∈ inventory src ++ more := by
  have visited : ∀ k : Fin 4, k ∈ DropC.indices DropC.program := by decide
  have mem (raw : Raw) (field : raw ∈ [e.1, e.2]) : raw ∈ inventory src ++ more :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, visited i,
      List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? atEntry, field⟩⟩)
  exact ⟨mem _ (by simp), mem _ (by simp)⟩

-- Derive the entire physical encoding one exact entry at a time.
-- Neither the old tail nor padding past the last live slot is used.
theorem recover {old : Heap} (source : Covers (pair (Stored bank)) old src t)
    (room : Shape h bs t) (layout : view bs = chains base (view src))
    (image : ValidImage bank physical base (inventory src ++ more)) :
    Covers (pair (Stored physical)) h bs t := by
  refine ⟨?_, room.separate⟩
  intro i
  refine ⟨room.valid i, room.owned i, room.extent i, room.used i, ?_⟩
  have prefix_ok (j : Nat) (bound : j ≤ (t.buckets i).length) :
      Encoding (pair (Stored physical)) ((t.buckets i).take j) ((bs i).bytes.take (j*48)) := by
    induction j with
    | zero => exact .empty
    | succ j ih =>
      have hit : j < (t.buckets i).length := bound
      obtain ⟨a, v, found, key, value⟩ := PayloadEdits.at_fields (source.stored i) hit
      obtain ⟨ka, vv⟩ := selected (more := more) found
      have k := image _ ka _ key
      have w := image _ vv _ value
      have klen := (TableABI.decodes k).2
      have vlen := (TableABI.decodes w).2
      have mapped : (entries (bs i))[j]? = some (translate base a, translate base v) := by
        have eq : entries (bs i) = (entries (src i)).map (entry base) := congrFun layout i
        rw [eq, List.getElem?_map, found]
        rfl
      rw [List.take_succ_eq_append_getElem hit, at_slot _ _ _ _ mapped]
      exact .push (ih (Nat.le_of_lt hit)) ⟨_, _, rfl, klen, vlen, k, w⟩ (by simp [klen, vlen])
  rw [room.used]
  simpa only [List.take_length] using prefix_ok _ (Nat.le_refl _)

theorem prepare (before : Valid bank n s t (args x d ++ later))
    (room : Shape h bs t) (bounded : Bounded h m)
    (layout : view bs = chains base (view s.blocks))
    (image : ValidImage bank physical base (inventory s.blocks ++ args x d))
    (distinct : (names ((inventory s.blocks ++ args x d).map (translate base))).Nodup) :
    Valid physical m ⟨h, bs, physical⟩ t (args x (arguments base d) ++ []) := by
  refine ⟨before.sound, bounded, recover before.covers room layout image, ?_⟩
  change PayloadPool.Owns physical physical (inventory bs ++ (args x (arguments base d) ++ []))
  rw [List.append_nil, contents layout, PlainEdit.inputs, ← List.map_append]
  refine ⟨distinct, ?_, fun _ _ => rfl⟩
  intro raw hit
  obtain ⟨q, active, rfl⟩ := List.mem_map.mp hit
  have reached : q ∈ inventory s.blocks ++ (args x d ++ later) := by
    rw [← List.append_assoc]
    exact List.mem_append_left _ active
  obtain ⟨v, stored⟩ := before.owns.stored q reached
  exact ⟨v, image _ active _ stored⟩

-- The two calls read their own byte heaps, perform the selected edit,
-- and execute both release phases. Compare the returned old bytes,
-- every descriptor of the new live prefix, and both ordered drop lists.
theorem call (before : Valid bank n s t (args x d ++ later)) (valid : keyOK x.key)
    (key : Stored bank x.key d.key) (data : Supplied bank x d)
    (room : Shape h bs t) (bounded : Bounded h m)
    (layout : view bs = chains base (view s.blocks))
    (image : ValidImage bank physical base (inventory s.blocks ++ args x d))
    (distinct : (names ((inventory s.blocks ++ args x d).map (translate base))).Nodup) :
    ∃ r next l actual,
      TableC.invoke t x.key x.value (decide (x.failAt = 1)) = some r ∧
      PayloadCall.call s x d n = some (next, l, (capture r).previous) ∧
      PayloadCall.call ⟨h, bs, physical⟩ x (arguments base d) m =
        some (actual, log base l, (capture r).previous) ∧
      view actual.blocks = chains base (view next.blocks) ∧
      Valid bank (n+1) next r.state later ∧ Valid physical (m+1) actual r.state [] ∧
      PayloadPool.drain physical (l.releases.map (translate base)) = some actual.pool := by
  have replica := prepare before room bounded layout image distinct
  have translated : Stored physical x.key (arguments base d).key :=
    image d.key (List.mem_append_right _ (by unfold args; cases x.value <;> simp)) _ key
  have supplied : Supplied physical x (arguments base d) := by
    unfold Supplied at data ⊢
    cases hv : x.value with
    | none => trivial
    | some v =>
      rw [hv] at data
      exact ⟨translated, image _ (List.mem_append_right _ (by simp [args, hv])) _ data.2⟩
  obtain ⟨r, next, l, invoked, ran, predicted, _, safe, _⟩ :=
    PayloadCall.safe before valid key data
  obtain ⟨q, actual, labels, same, physicalRun, effect, _, ok, _, freed, _⟩ :=
    PayloadCall.safe replica valid translated supplied
  have eq : q = r := Option.some.inj (same.symm.trans invoked)
  subst q
  change PayloadPredict.next t (view bs) x (arguments base d) = (view actual.blocks, labels) at effect
  rw [layout, PlainEdit.predict, predicted, Prod.map, Prod.mk.injEq] at effect
  rw [← effect.2] at physicalRun freed
  refine ⟨r, next, l, actual, invoked, ran, physicalRun, effect.1.symm, safe, ok, ?_⟩
  rw [PayloadFlow.Log.releases, List.map_append]
  exact freed

run_cmd do
  checkNativeProofAxioms ``shape
  checkNativeProofAxioms ``contents
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``prepare
  checkNativeProofAxioms ``call

end NativeProof.PlainMove
