import LocalCDirectEnterFirst
import LocalCEntryFirst

/-!
Exercise a populated bucket by executing the projected successful append
writes followed by acquisition of a query with the same bytes. The old
allocation and payload are supplied independently of the input registry.
This is a test of the table and owner updates, not a second harness row.
-/
namespace NativeProof.LocalCEnter
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCGuardLog (Difference)
open LocalCPrepare (Row Static Same pair paired clock Answer repeatedAnswer)
open LocalCEntry (Operands Single x firstInsertion)
open LocalCLookupIO (seq)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m u : Memory} {f g : Files} {delta : Difference}
  {d ptr id insert : Nat} {key val valuePart incoming : List Byte}

theorem rowAfter (before : Row v m insert) (s : Static v u)
    (frame : ∀ j, (216 ≤ j ∧ j < 224) ∨ (864 ≤ j ∧ j < 8208) → u j = m j) :
    Row v u insert := by
  have read {a n : Nat} (lo : 864 ≤ a) (hi : a+n ≤ 8208) : Same m u a n :=
    fun _ _ => frame _ (by omega)
  have flag : Same m u 216 8 := fun _ _ => frame _ (by omega)
  refine ⟨⟨⟨s,Same.wordAt (read (by decide) (by decide)) before.pool.live,
    Same.wordAt (read (by decide) (by decide)) before.pool.serial,
    Same.wordAt (read (by decide) (by decide)) before.pool.tick⟩,
    by decide,fun _ h => by omega,?_⟩,
    Same.wordAt (read (by decide) (by decide)) before.outside,
    Same.wordAt (read (by decide) (by decide)) before.row,
    Same.wordAt (read (by decide) (by decide)) before.drops,flag.wordAt before.flagRead⟩
  intro j lo hi
  exact (frame j (Or.inr ⟨Nat.le_trans (by decide) lo,hi⟩)).trans (before.pool.free j lo hi)

def seeded (v : Visible) (d ptr id : Nat) (key valuePart incoming val : List Byte) :=
  seq (LocalCEntry.first v d ptr id key valuePart incoming) (pair v key val)

theorem again (p : Policy) (o : Order) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (op : Operands v m d ptr id key valuePart incoming)
    (before : LocalCPrepare.First v m insert) (limit : insert ≤ 1)
    (size : val.length ≤ 8) (skip : insert = 0 → val = []) :
    let q := seeded v d ptr id key valuePart incoming val
    Checked v p m f g (plain v q o) (observed v q o (clock key val) delta)
      (fun t => Answer v t key 1 0 1) := by
  obtain ⟨t,writes,s,old,frame⟩ := firstInsertion p op before.zeroTable before.zeroOwners
  obtain ⟨u,read,inputs⟩ := paired p (rowAfter before.rowState s frame) op.bounded size skip
  obtain ⟨entry,tail,room,info,hit⟩ := old.again inputs.frame inputs.input
  apply joined o io fresh different (writes.thenDo read) inputs entry tail room
  intro j z done state
  have pos : j = 0 := by
    by_cases ne : j = 0
    · exact ne
    exfalso
    apply done.skipped 0 (Nat.zero_le _) (Nat.pos_of_ne_zero ne)
    rw [info]
    exact hit
  subst j
  exact repeatedAnswer inputs.input.slot info limit state

run_cmd do
  checkNativeProofAxioms ``rowAfter
  checkNativeProofAxioms ``again

end NativeProof.LocalCEnter
