import TableHistory

/-!
Account for the four bucket buffers after the last direct call and before
destruction. Derive the table from the reports of one uninterrupted run.
A small, reversible test encoding witnesses the descriptor premise on
the observed inputs. It is independent of the native pointer layout.
-/
namespace NativeProof.TableExit
open GetAllocation (Bytes)
open HistoryTable (TableState initial)
open TableReplay (Input Report decode reports r35 inputs)
open TableHistory (Supply run execute)
open TableHeap (Encodes)
open GrowHeap (Heap live)
open TableArena (Blocks Covers)
open BucketLayout (Descriptor pair)

-- No reports means the input table is unchanged. Otherwise the last
-- report describes the returned table, including after a refusal.
theorem final_state {supply : Supply} {n : Nat} {h last : Heap} {bs blocks : Blocks}
    {t out : TableState} {xs : List Input} {rs : List Report}
    (ran : run supply n h bs t xs = some (last, blocks, out, rs)) :
    rs.foldl (fun _ r => decode r) t = out := by
  induction xs generalizing n h bs t rs with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at ran
    rw [← ran.2.2.2, ran.2.2.1]
    rfl
  | cons x xs ih =>
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
    obtain ⟨r, _, ⟨mid, new⟩, _, ⟨h', bs', t', tail⟩, recurse, eq⟩ := ran
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
    rw [List.foldl_cons, TableReplay.roundtrip]
    exact ih recurse

def width (i : Fin 4) : Nat := if i = 1 then 384 else 48

def Footprint (last : Heap) (blocks : Blocks) : Prop :=
  ∃ name : Fin 4 → Nat,
    (∀ i j, name i = name j → i = j) ∧
    (∀ i, live (blocks i) = some (name i) ∧ last (name i) = some (blocks i).bytes ∧
      (blocks i).len = 0 ∧ (blocks i).bytes.length = width i) ∧
    (∀ p, last p ≠ none ↔ ∃ i, name i = p)

private theorem footprint {repr : Descriptor} {last : Heap} {blocks : Blocks}
    (covers : Covers (pair repr) last blocks (decode r35))
    (all : ∀ p, last p ≠ none ↔ ∃ i, live (blocks i) = some p) :
    Footprint last blocks := by
  have expected : ∀ i : Fin 4, (decode r35).buckets i = [] ∧
      (decode r35).capacity i * 48 = width i ∧ width i ≠ 0 := by decide
  have size (i : Fin 4) := (covers.stored i).extent.trans (expected i).2.1
  let name := fun i => (blocks i).ptr.getD 0
  have named (i : Fin 4) : live (blocks i) = some (name i) := by
    have pos : (blocks i).bytes.length ≠ 0 := by rw [size]; exact (expected i).2.2
    obtain ⟨q, ptr, _⟩ := (covers.stored i).owned pos
    simp [live, pos, name, ptr]
  refine ⟨name, ?_, ?_, ?_⟩
  · intro i j eq
    exact covers.separate i j _ (named i) (by rw [eq, named])
  · intro i
    refine ⟨named i, TableArena.in_heap covers (named i), ?_, size i⟩
    rw [(covers.stored i).used, (expected i).1]
    rfl
  · intro p
    simp only [all, named, Option.some.injEq]

theorem observed (repr : Descriptor) (supply : Supply)
    (encoded : ∀ n, ∀ x ∈ inputs, Encodes repr x.key x.value (supply n x)) :
    ∃ last blocks, execute supply 0 (fun _ => none) inputs =
      some (last, blocks, decode r35, reports) ∧ Footprint last blocks := by
  obtain ⟨last, blocks, out, done, covers, all⟩ := TableHistory.observed repr supply encoded
  have ran := done
  rw [execute, FreshC.table_eq, Option.bind_some] at ran
  have eq : decode r35 = out := final_state ran
  subst out
  exact ⟨last, blocks, done, footprint covers all⟩

-- A length byte distinguishes an empty string from embedded zero bytes.
def packet (v : Bytes) : List UInt8 :=
  UInt8.ofNat v.length :: (v.map (fun x => UInt8.ofNat x.toNat) ++ List.replicate (23 - v.length) 0)

def unpack (raw : List UInt8) : Bytes :=
  ((raw.drop 1).take (raw.headD 0).toNat).map (fun x => (x.toNat : Int))

def sample : Supply := fun _ x => ⟨packet x.key, packet (x.value.getD [])⟩

theorem sample_encoded :
    ∀ n, ∀ x ∈ inputs, Encodes (fun v raw => unpack raw = v) x.key x.value (sample n x) := by
  have fit : ∀ x ∈ inputs, unpack (packet x.key) = x.key ∧ (packet x.key).length = 24 ∧
      unpack (packet (x.value.getD [])) = x.value.getD [] ∧
      (packet (x.value.getD [])).length = 24 := by decide +kernel
  intro n x hx
  have ok := fit x hx
  cases e : x.value with
  | none => trivial
  | some v =>
    rw [e] at ok
    simpa only [Encodes, sample, e] using ok

theorem witness :
    ∃ last blocks, execute sample 0 (fun _ => none) inputs =
      some (last, blocks, decode r35, reports) ∧ Footprint last blocks := by
  exact observed _ _ sample_encoded

run_cmd do
  checkNativeProofAxioms ``final_state
  checkNativeProofAxioms ``observed
  checkNativeProofAxioms ``sample_encoded
  checkNativeProofAxioms ``witness

end NativeProof.TableExit
