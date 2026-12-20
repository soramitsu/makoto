import LocalCPrepareEntry

/-!
Preserve the refusal index and both incoming IDs for a subsequent
insertion. Keep the additional 48-byte allocation range free through
table construction, the first row guard and both input calls.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte inside)
open LocalCEvaluation (Policy)
open LocalCPrepare
open LocalCInput (descriptor)
open LocalCCalloc (Grant)
open LocalCTest (word)

abbrev Spare (v : Visible) (m : Memory) := Grant v m 8208 48

def ident (i : Nat) (bs : List Byte) := if bs = [] then 0 else i+1

structure Arguments (v : Visible) (m : Memory) (key val : List Byte) (refused : Nat) : Prop where
  counts : Counts v m (count key val)
  left : Object v m 0 24 key
  right : Object v m (used 0 key) 7008 val
  keyID : word v m 6992 8 = some (ident 0 key)
  valID : word v m 7000 8 = some (ident (used 0 key) val)
  flag : word v m 216 8 = some 1
  attempt : word v m 6976 8 = some refused
  table : LocalCTableInit.Zero m 64 96
  owners : LocalCTableInit.Zero m 256 608
  grant : Spare v m

variable {m u t : Memory} {v : Visible} {rows refused i : Nat}
  {order : List (Fin 4)} {key val : List Byte}

theorem keepGrant (grant : Spare v m) (same : Same m u 8208 48) : Spare v u :=
  ⟨grant.base,grant.nonempty,grant.bound,grant.exposed,fun j hj =>
    (same j hj).trans (grant.unused j hj)⟩

theorem startup (p : Policy) (init : Initial v m) (grant : Spare v m)
    (perm : order.Perm [0,1,2,3]) (start : 1 ≤ rows) (bound : rows ≤ 35)
    (limit : refused ≤ 2) :
    ∃ u, Run v p (boot v order rows 1 refused) m u ∧
      word v u 6976 8 = some refused ∧ Spare v u := by
  obtain ⟨add,t,es,run,zero,frame,temp,_⟩ := LocalCTableInit.checked (m := m) (v := v) p perm
    (init.s.pub (by decide)) (init.s.space (by decide))
    (init.s.pub (by decide)) (init.s.space (by decide))
  have built : Run v p (LocalCTableInit.program order) m t := ⟨add,es,run⟩
  have s : Static v t := by
    refine ⟨init.s.visible,?_⟩
    intro j hj
    by_cases tab : 64 ≤ j ∧ j < 160
    · have h := LocalCTableInit.zeroWritable (a := 64) (m := t) (n := 96)
        zero (j-64) (by omega)
      simpa only [Nat.add_sub_of_le tab.1,Nat.zero_add] using h
    by_cases tmp : 4096 ≤ j ∧ j < 4384
    · simpa only [Nat.add_sub_of_le tmp.1,Nat.zero_add] using temp (j-4096) (by omega)
    rw [frame _ (by omega) (by omega)]
    exact init.s.writable j hj
  have live : word v t 864 8 = some 0 := zeroWord (s.pub (by decide)) (by
    intro j hj
    rw [frame _ (by omega) (by omega)]
    exact init.zero _ (by omega) (by omega))
  obtain ⟨w,entered,after,_,_,row⟩ := rowStarted p s live start bound false
  obtain ⟨u,flags,_,_,got,_,fixed⟩ := flagsSet p after (Nat.le_refl 1) limit
  refine ⟨u,built.thenDo (entered.thenDo flags),got,keepGrant grant ?_⟩
  intro j hj
  rw [fixed, row, frame]
  all_goals first | omega | (simp only [inside]; omega)

theorem secondInput (p : Policy) (pool : Pool v m i) (idx : i < 2)
    (test : word v m 216 8 = some 1) (outside : word v m 880 4 = some 0)
    (limit : val.length ≤ 8) :
    ∃ u, Run v p (second v i val) m u ∧ Value v m u i val ∧
      word v u 7000 8 = some (ident i val) := by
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
  obtain ⟨t,run,out⟩ := read p next idx ((low _ _ (by decide)).wordAt outside) limit
    (id := 7000) (dst := 7008) ⟨by decide,by decide⟩
  have last : Run v p (valRead v i val) u t := by
    apply Run.read ((low _ _ (by decide)).wordAt test) (valInserted v i val)
    exact run
  refine ⟨t,init.thenDo last,⟨out.pool,out.obj,?_⟩,out.idWord⟩
  intro j h
  exact (out.frame j h).trans (w.frame j (by rw [LocalCInput.width];exact h.2.2))

theorem arguments (p : Policy) (init : First v m 1) (grant : Spare v m)
    (attempt : word v m 6976 8 = some refused)
    (leftLimit : key.length ≤ 8) (rightLimit : val.length ≤ 8) :
    ∃ u, Run v p (pair v key val) m u ∧ Arguments v u key val refused := by
  obtain ⟨u,first,left⟩ := read p init.rowState.pool (by decide) init.outside leftLimit
    (id := 6992) (dst := 24) ⟨by decide,by decide⟩
  have fix (a n : Nat) (h : ∀ j, j < n → Fixed (a+j)) : Same m u a n :=
    fun j hj => fixed left (h j hj)
  have test := (fix 216 8 (by intro j hj; unfold Fixed; omega)).wordAt init.flag
  have outside := (fix 880 4 (by intro j hj; unfold Fixed; omega)).wordAt init.outside
  have idx : used 0 key < 2 := by unfold used;split <;> decide
  obtain ⟨t,last,right,id⟩ := secondInput p left.pool idx test outside rightLimit
  have stable {a n : Nat} (h : a+n ≤ 864 ∨ (6976 ≤ a ∧ a+n ≤ 7000) ∨ 8208 ≤ a) :
      Same u t a n := by
    intro j hj
    apply right.frame
    simp only [Spared,Far,Untouched,event,heap,block,inside]
    omega
  have earlier : Same m u 6976 8 := by
    intro j hj
    apply left.frame
    simp only [Spared,Far,Untouched,event,heap,block,inside]
    omega
  have kept {a n : Nat} (h : a+n ≤ 864 ∨ 8208 ≤ a) (away : 64 ≤ a) : Same m t a n := by
    apply Same.trans (u := u) _ (stable (by omega))
    intro j hj
    apply left.frame
    simp only [Spared,Far,Untouched,event,heap,block,inside]
    omega
  refine ⟨t,first.thenDo last,right.pool.toCounts,keepKey left.obj right,right.obj,
    (stable (by decide)).wordAt left.idWord,id,(stable (by decide)).wordAt test,
    (stable (by decide)).wordAt (earlier.wordAt attempt),?_,?_,keepGrant grant (kept (by decide) (by decide))⟩
  · intro j hj
    exact (kept (a := 64) (n := 96) (by decide) (by decide) j hj).trans (init.zeroTable j hj)
  · intro j hj
    exact (kept (a := 256) (n := 608) (by decide) (by decide) j hj).trans (init.zeroOwners j hj)

run_cmd do
  checkNativeProofAxioms ``keepGrant
  checkNativeProofAxioms ``startup
  checkNativeProofAxioms ``secondInput
  checkNativeProofAxioms ``arguments

end NativeProof.LocalCAppend
