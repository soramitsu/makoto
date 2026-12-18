import LocalCEntryAppend

/-!
One populated-table witness obtained by the two write projections.
The operands are the granted destination, live prior key bytes, the
second half of the pair, the owner id and the incoming id pair. The
selected index is computed by hashing the supplied key. The proof
does not execute the generated allocator, the success branch or the
remaining caller statements.
-/
namespace NativeProof.LocalCEntry
open LocalCFrame (Byte Memory Visible Cell window value inside)
open LocalCMove (Public Readable Writable)
open LocalCInput (descriptor width Write)
open LocalCPrepare (Run Static Same)
open LocalCHash (bucket)
open LocalCTableInit (Zero zeroReadable)
open LocalCEvaluation (Policy)
open LocalCLookupIO (seq)
open LocalCCandidate (metadata)
open LocalCDecision (data)

attribute [local irreducible] LocalCImages.scalar

structure Operands (v : Visible) (m : Memory) (d ptr id : Nat)
    (key valuePart incoming : List Byte) : Prop where
  env : Static v m
  heap : 8208 ≤ d
  aligned : d % 8 = 0
  endAddr : d+48 < 2^64
  pub : Public v d 48
  space : Writable m d 48
  bounded : key.length ≤ 8
  payload : 8208 ≤ ptr ∨ (ptr = 0 ∧ key.length = 0)
  limit : ptr+key.length < 2^64
  separate : ptr+key.length ≤ d ∨ d+48 ≤ ptr
  exposed : Public v ptr key.length
  content : Readable m ptr key.length
  bytes : (window m ⟨ptr,key.length⟩).map value = key
  identity : id < 2^64
  valueSize : valuePart.length = 24
  pairSize : incoming.length = 16

def pair (ptr : Nat) (key valuePart : List Byte) :=
  descriptor ptr key.length ++ valuePart

def first (v : Visible) (d ptr id : Nat) (key valuePart incoming : List Byte) :=
  let i := (bucket key).val
  seq (append v (cell i) d (pair ptr key valuePart))
    (record v (chain i) id incoming)

variable {v : Visible} {m t u : Memory} {a i d ptr id : Nat}
  {key valuePart incoming : List Byte}

private theorem prefixImage {xs ys : List Byte}
    (h : window u ⟨a,(xs ++ ys).length⟩ = (xs ++ ys).map Cell.byte) :
    window u ⟨a,xs.length⟩ = xs.map Cell.byte := by
  have small : window u ⟨a,xs.length⟩ = (window u ⟨a,(xs ++ ys).length⟩).take xs.length := by
    apply List.ext_getElem
    · simp [window]
    · intro j _ _
      simp [window]
  rw [small,h,List.map_append]
  simp

theorem Operands.written (op : Operands v m d ptr id key valuePart incoming)
    (idx : i < 4) (child : Written v m t (cell i) d d (pair ptr key valuePart))
    (parent : Written v t u (chain i) id (chain i+24) incoming) :
    Resident v u d ∧ data u d = key ∧
      ((metadata u d).len ≠ 0 → 8208 ≤ (metadata u d).ptr) := by
  have hi : chain i + 24 + incoming.length ≤ 864 := by
    rw [op.pairSize]; unfold chain; omega
  have base := op.heap
  have moved : Same t u d (descriptor ptr key.length).length := by
    intro j hj
    apply parent.frame <;> simp only [inside] <;> omega
  have bytes : window u ⟨d,(descriptor ptr key.length).length⟩ =
      (descriptor ptr key.length).map Cell.byte :=
    (LocalCHash.Same.image moved).trans (prefixImage (ys := valuePart) child.bytes)
  have view : Write u u d (descriptor ptr key.length) := ⟨bytes,fun _ _ => rfl⟩
  have limit := op.limit
  obtain ⟨live,eq⟩ := view.header (by omega) (by omega)
  have actual := op.payload
  have len : (pair ptr key valuePart).length = 48 := by
    rw [pair,List.length_append,width,op.valueSize]
  have low : cell i + 24 ≤ 160 := by unfold cell; omega
  have stable : Same m u ptr key.length := by
    intro j hj
    have sep := op.separate
    exact (parent.frame _ (by simp only [inside]; omega) (by simp only [inside]; omega)).trans
      (child.frame _ (by simp only [inside]; omega) (by simp only [inside,len]; omega))
  refine ⟨⟨fun j h => op.pub j (by omega),live,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [eq]; exact op.bounded
  · rw [eq]
  · rw [eq]; change 864 ≤ ptr ∨ (ptr = 0 ∧ key.length = 0); omega
  · rw [eq]; exact op.limit
  · rw [eq]; exact op.exposed
  · rw [eq]; exact stable.live op.content
  · rw [data,eq]; exact congrArg (List.map value) (LocalCHash.Same.image stable) |>.trans op.bytes
  · rw [eq]; change key.length ≠ 0 → 8208 ≤ ptr; omega

theorem other {j : Nat} (idx : i < 4) (pos : j < 4) (different : i ≠ j)
    (op : Operands v m d ptr id key valuePart incoming) (table : Zero m 64 96)
    (owners : Zero m 256 608) (child : Written v m t (cell i) d d (pair ptr key valuePart))
    (parent : Written v t u (chain i) id (chain i+24) incoming) :
    Bucket v u j ∧ image u j = ⟨0,0,0⟩ := by
  have upper := op.heap
  have size := op.pairSize
  have left : Zero u (cell j) 24 := by
    intro l hl
    rw [parent.frame,child.frame]
    · exact zeroPart table (b := cell j) (k := 24) (by unfold cell; omega)
        (by unfold cell; omega) l hl
    all_goals simp only [inside,cell,chain]; omega
  have right : Zero u (chain j) 24 := by
    intro l hl
    rw [parent.frame,child.frame]
    · exact zeroPart owners (b := chain j) (k := 24) (by unfold chain; omega)
        (by unfold chain; omega) l hl
    all_goals simp only [inside,cell,chain]; omega
  have zero : image u j = ⟨0,0,0⟩ := zeroFields left
  refine ⟨⟨zeroReadable left,zeroReadable right,?_,?_,?_,?_,?_,?_,?_,?_⟩,zero⟩
  all_goals simp only [zero,zeroFields right]
  all_goals first | decide | intro l hl; exact (Nat.not_lt_zero l hl).elim

structure Single (v : Visible) (u : Memory) (d : Nat) (key : List Byte) : Prop where
  table : All v u
  external : External u
  limited : ∀ insert bs, Available u insert bs
  result : image u (bucket key).val = ⟨d,1,1⟩
  read : data u d = key

theorem single (op : Operands v m d ptr id key valuePart incoming)
    (table : Zero m 64 96) (owners : Zero m 256 608)
    (child : Written v m t (cell (bucket key).val) d d (pair ptr key valuePart))
    (parent : Written v t u (chain (bucket key).val) id (chain (bucket key).val+24) incoming) :
    Single v u d key := by
  let i := (bucket key).val
  have idx := (bucket key).isLt
  have same : Same t u (cell i) 24 := by
    intro l hl
    apply parent.frame <;> simp only [inside,cell,chain,i] <;> omega
  have tableWords := child.words.after same
  have header : image u i = ⟨d,1,1⟩ := tableWords.fields
  obtain ⟨live,read,high⟩ := op.written idx child parent
  have rest := fun {j} (pos : j < 4) (ne : i ≠ j) =>
    other idx pos ne op table owners child parent
  refine ⟨?_,?_,?_,header,read⟩
  · intro j pos
    by_cases ne : i ≠ j
    · exact (rest pos ne).1
    have eq : i = j := by omega
    subst j
    refine ⟨tableWords.live,parent.words.live,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [header,parent.words.fields]
    · rw [header,parent.words.fields]
    · rw [header]; exact Nat.le_refl 1
    · rw [header]; exact show 1 ≤ 8 by decide
    · rw [header]; exact fun _ => Nat.le_trans (by decide) op.heap
    · rw [header]; exact op.aligned
    · rw [header]; exact op.endAddr
    intro j hj
    rw [header] at hj
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    rw [address,header]
    exact live
  · intro j pos l hl
    by_cases ne : i ≠ j
    · rw [(rest pos ne).2] at hl; exact (Nat.not_lt_zero _ hl).elim
    have eq : i = j := by omega
    subst j
    rw [header] at hl
    have : l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
    subst l
    rw [address,header]
    exact ⟨op.heap,high⟩
  intro insert bs
  have cap : (image u (bucket bs).val).cap ≤ 1 := by
    by_cases ne : i ≠ (bucket bs).val
    · rw [(rest (bucket bs).isLt ne).2]; decide
    have eq : i = (bucket bs).val := by omega
    rw [← eq,header]; exact Nat.le_refl 1
  intro _ _ large
  exact (Nat.not_lt_of_le (Nat.le_trans cap (by decide)) large).elim

theorem firstInsertion (p : Policy) (op : Operands v m d ptr id key valuePart incoming)
    (table : Zero m 64 96) (owners : Zero m 256 608) :
    ∃ u, Run v p (first v d ptr id key valuePart incoming) m u ∧
      Static v u ∧ Single v u d key ∧
      (∀ j, (216 ≤ j ∧ j < 224) ∨ (864 ≤ j ∧ j < 8208) → u j = m j) := by
  let i := (bucket key).val
  have idx : i < 4 := (bucket key).isLt
  have h := op.endAddr
  have d0 := op.heap
  have width48 : (pair ptr key valuePart).length = 48 := by
    rw [pair,List.length_append,width,op.valueSize]
  have left : Zero m (cell i) 24 :=
    zeroPart table (by unfold cell; omega) (by unfold cell; omega)
  obtain ⟨t,call,child⟩ := appended (bs := pair ptr key valuePart) (d := d) p op.env
    (by unfold cell; omega) left (by omega) (by unfold cell; omega)
    (by rw [width48]; exact op.pub) (by rw [width48]; exact op.space)
  have right : Zero t (chain i) 24 := by
    intro j hj
    rw [child.frame]
    · exact zeroPart owners (b := chain i) (k := 24) (by unfold chain; omega)
        (by unfold chain; omega) j hj
    all_goals simp only [inside,chain,cell]; omega
  have mid := op.env.after child.map
  obtain ⟨u,harness,parent⟩ := recorded (bs := incoming) p mid
    (by rw [op.pairSize]; unfold chain; omega) right op.identity
  refine ⟨u,call.thenDo harness,mid.after parent.map,single op table owners child parent,?_⟩
  intro j pos
  have size := op.pairSize
  rw [parent.frame,child.frame]
  all_goals simp only [inside,chain,cell] <;> omega

theorem Single.again {insert : Nat} (old : Single v m d key) (same : Frame m u)
    (query : Input v u ptr insert key) :
    LocalCLookup.Entry v u x ∧ LocalCLookup.Tail v u x insert ∧ Fits u insert ∧
      x.info u = ⟨d,1,1⟩ ∧ data u d = data u 24 := by
  have idx := (bucket key).isLt
  have known := (preserved old.table old.external same).1
  have permission := available old.table old.external same (old.limited insert key)
  obtain ⟨entry,tail,slot,room⟩ := established query known permission
  have found := (same.header idx).trans old.result
  have row := ((old.table _ idx).same idx old.external same).2 0
    (by rw [old.result]; exact Nat.zero_lt_succ 0)
  rw [address,address,old.result,found] at row
  refine ⟨entry,tail,room,?_,Eq.trans row (old.read.trans query.value.symm)⟩
  change image u (x.slot u) = _
  rw [slot]; exact found

run_cmd do
  checkNativeProofAxioms ``Operands.written
  checkNativeProofAxioms ``other
  checkNativeProofAxioms ``single
  checkNativeProofAxioms ``firstInsertion
  checkNativeProofAxioms ``Single.again

end NativeProof.LocalCEntry
