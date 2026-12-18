import LocalCPrepareRead
import LocalCEntryFrame

/-!
Pair the key with an optional value. Even a removal initializes the
value local before the test of insert. Its descriptor is passed by value
to record_inputs on both paths. The second input cannot change the
first key's block fields, descriptor, or bytes.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCMove (Readable)
open LocalCInput (descriptor put)
open LocalCCandidate (metadata)
open LocalCDecision (data)
open LocalCTest (word)
open LocalCLookupIO (seq)

def valInit (v : Visible) := put v 7008 (descriptor 0 0)

def valRead (v : Visible) (i : Nat) (bs : List Byte) : Code :=
  LocalCHash.load v 216 8 fun flag =>
    if flag = 0 then .done () else readInput v i 7000 7008 bs

def second (v : Visible) (i : Nat) (bs : List Byte) := seq (valInit v) (valRead v i bs)

structure Value (v : Visible) (m u : Memory) (i : Nat) (bs : List Byte) : Prop where
  pool : Pool v u (used i bs)
  obj : Object v u i 7008 bs
  frame : ∀ j, Spared i 7000 7008 j → u j = m j

variable {v : Visible} {m u t : Memory} {i flag : Nat} {bs key val : List Byte}

theorem readsInserted (v : Visible) (i id dst : Nat) (bs : List Byte) :
    Inserts v (readInput v i id dst bs) (readInput v i id dst bs) := by
  unfold readInput
  apply LocalCHash.loadInserts
  intro x
  split
  · exact LocalCHash.joinInserts (beforeInserts ..) (LocalCInput.inserts ..)
  · exact .stop

theorem valInserted (v : Visible) (i : Nat) (bs : List Byte) :
    ∀ x : Nat, Inserts v (if x = 0 then (.done () : Code) else readInput v i 7000 7008 bs)
      (if x = 0 then .done () else readInput v i 7000 7008 bs) := by
  intro x
  split
  · exact .done
  · exact readsInserted ..

theorem valueRun (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (test : word v m 216 8 = some flag) (outside : word v m 880 4 = some 0)
    (limit : bs.length ≤ 8) (skip : flag = 0 → bs = []) :
    ∃ u, Run v p (second v i bs) m u ∧ Value v m u i bs := by
  obtain ⟨u,init,w⟩ := putRun p pool.s 7008 (descriptor 0 0) (by rw [LocalCInput.width]; decide)
  have low (a n : Nat) (bound : a+n ≤ 7008) : Same m u a n := w.same (.inl bound)
  have next : Pool v u i := by
    refine ⟨⟨pool.s.after (mapped w),(low _ _ (by decide)).wordAt pool.live,
      (low _ _ (by decide)).wordAt pool.serial,(low _ _ (by decide)).wordAt pool.tick⟩,by omega,?_,?_⟩
    · intro j hj
      exact (low _ _ (by unfold block; omega)).wordAt (pool.slots j hj)
    · intro j hlo hhi
      rw [w.frame _ (by simp only [inside,LocalCInput.width]; unfold heap at hlo; omega)]
      exact pool.free _ hlo hhi
  have preserved (j : Nat) (h : Spared i 7000 7008 j) : u j = m j :=
    w.frame j (by rw [LocalCInput.width];exact h.2.2)
  have got := (low _ _ (by decide)).wordAt test
  by_cases zero : flag = 0
  · subst flag
    have empty := skip rfl
    subst bs
    obtain ⟨live,fields⟩ := w.header (by decide) (by decide)
    have dataNil : data u 7008 = [] := by simp [data,fields,LocalCFrame.window]
    have val : Object v u i 7008 [] :=
      ⟨live,fields,(fun _ h => by cases h),dataNil,by decide,fun h => (h rfl).elim⟩
    exact ⟨u,init.thenDo (Run.read got (valInserted v i []) Run.skip),next,val,preserved⟩
  obtain ⟨t,run,out⟩ := read p next idx ((low _ _ (by decide)).wordAt outside) limit
    (id := 7000) (dst := 7008) ⟨by decide,by decide⟩
  have last : Run v p (valRead v i bs) u t := by
    apply Run.read got (valInserted v i bs)
    rwa [if_neg zero]
  exact ⟨t,init.thenDo last,out.pool,out.obj,fun j h =>
    (out.frame j h).trans (preserved j h)⟩

theorem keepKey (obj : Object v m 0 24 key) (after : Value v m u (used 0 key) val) :
    Object v u 0 24 key := by
  have kept : Same m u 24 24 := by
    intro j hj
    apply after.frame
    unfold Spared Far Untouched event heap block
    simp only [inside]
    omega
  have same : metadata u 24 = metadata m 24 := by
    have head : LocalCHash.Same m u 24 24 := kept
    unfold metadata
    rw [show LocalCImages.scalar u 24 8 = LocalCImages.scalar m 24 8 from head.field 0 (by decide),
      head.field 8 (by decide),head.field 16 (by decide)]
  have bytes : LocalCHash.Same m u (address 0 key) key.length := by
    intro j hj
    have pos : key ≠ [] := by intro nil; simp [nil] at hj
    have limit := obj.limit
    apply after.frame
    simp only [address,used,if_neg pos,Spared,Far,Untouched,event,heap,block,inside]
    omega
  refine ⟨kept.live obj.live,same.trans obj.fields,bytes.readable obj.bytes,?_,obj.limit,?_⟩
  · refine Eq.trans ?_ obj.value
    rw [data,data,same,obj.fields,bytes.image]
  · intro pos
    apply (obj.reg pos).keep
    intro j hj
    apply after.frame
    simp only [used,if_neg pos,Spared,Far,Untouched,event,heap,block,inside]
    omega

def pair (v : Visible) (key val : List Byte) :=
  seq (readInput v 0 6992 24 key) (second v (used 0 key) val)

def count (key val : List Byte) := used (used 0 key) val

structure Row (v : Visible) (m : Memory) (flag : Nat) : Prop where
  pool : Pool v m 0
  outside : word v m 880 4 = some 0
  row : word v m 6960 8 = some 1
  drops : word v m 6984 8 = some 0
  flagRead : word v m 216 8 = some flag

structure Pair (v : Visible) (m u : Memory) (flag : Nat) (key val : List Byte) : Prop where
  pool : Pool v u (count key val)
  left : Object v u 0 24 key
  inputs : LocalCRecord.Input v u (count key val) flag
  frame : LocalCEntry.Frame m u
  outside : word v u 880 4 = some 0
  row : word v u 6960 8 = some 1

def Fixed (j : Nat) :=
  (64 ≤ j ∧ j < 160) ∨ (256 ≤ j ∧ j < 864) ∨ 8208 ≤ j ∨
  (880 ≤ j ∧ j < 884) ∨ (6960 ≤ j ∧ j < 6968) ∨
  (6984 ≤ j ∧ j < 6992) ∨ (216 ≤ j ∧ j < 224)

theorem fixed (h : Returned v m u 0 6992 24 key) {j : Nat} (ok : Fixed j) : u j = m j := by
  apply h.frame
  unfold Fixed at ok
  simp only [Spared,Far,Untouched,event,heap,block,inside]
  omega

theorem paired (p : Policy) (env : Row v m flag) (keyLimit : key.length ≤ 8)
    (valLimit : val.length ≤ 8) (skip : flag = 0 → val = []) :
    ∃ u, Run v p (pair v key val) m u ∧ Pair v m u flag key val := by
  obtain ⟨u,first,left⟩ := read p env.pool (by decide) env.outside keyLimit
    (id := 6992) (dst := 24) ⟨by decide,by decide⟩
  have fix (a n : Nat) (h : ∀ j, j < n → Fixed (a+j)) : Same m u a n :=
    fun j hj => fixed left (h j hj)
  have test := (fix 216 8 (by intro j hj; unfold Fixed; omega)).wordAt env.flagRead
  have outside := (fix 880 4 (by intro j hj; unfold Fixed; omega)).wordAt env.outside
  have idx : used 0 key < 2 := by unfold used;split <;> decide
  obtain ⟨t,last,right⟩ := valueRun p left.pool idx test outside valLimit skip
  have preserved (j : Nat) (ok : Fixed j) : t j = m j := by
    refine (right.frame j ?_).trans (fixed left ok)
    unfold Fixed at ok
    simp only [Spared,Far,Untouched,event,heap,block,inside]
    omega
  have stable (a n : Nat) (h : ∀ j, j < n → Fixed (a+j)) : Same m t a n :=
    fun j hj => preserved _ (h j hj)
  have obj := keepKey left.obj right
  have stat := right.pool.s
  have keptFlag := (stable 216 8 (by intro j hj; unfold Fixed; omega)).wordAt env.flagRead
  have more : used 0 key ≤ count key val := by
    unfold count
    change used 0 key ≤ if val = [] then used 0 key else used 0 key+1
    split <;> omega
  refine ⟨t,first.thenDo last,right.pool,obj,⟨?_,right.pool.live,right.pool.bounded,keptFlag,
    stat.pub (by decide),obj.live,stat.pub (by decide),right.obj.live,obj.descriptor more,
    right.obj.descriptor (Nat.le_refl _),right.pool.slots⟩,?_,?_,?_⟩
  · exact (stable _ _ (by intro j hj; unfold Fixed; omega)).wordAt env.drops
  · intro j hj
    apply preserved
    unfold Fixed
    omega
  · exact (stable _ _ (by intro j hj; unfold Fixed; omega)).wordAt env.outside
  · exact (stable _ _ (by intro j hj; unfold Fixed; omega)).wordAt env.row

run_cmd do
  checkNativeProofAxioms ``readsInserted
  checkNativeProofAxioms ``valInserted
  checkNativeProofAxioms ``valueRun
  checkNativeProofAxioms ``keepKey
  checkNativeProofAxioms ``fixed
  checkNativeProofAxioms ``paired

end NativeProof.LocalCPrepare
