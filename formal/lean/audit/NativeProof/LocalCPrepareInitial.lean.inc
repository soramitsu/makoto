import LocalCPrepareCaller
import LocalCTableInit

/-!
The harness starts with zero-initialized static owners and bookkeeping,
a writable area for its automatic objects and two available allocations.
The table and the caller's local flags do not have to be initialized.
Construct them by executing the C constructor, scanner and first loop
guard, and show that the new object writes preserve the static values.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Visible Memory inside Byte)
open LocalCEvaluation (Policy)
open LocalCMove (Writable Public)
open LocalCTest (word little)
open LocalCTableInit (Zero zeroReadable zeroWritable zeroReads)
open LocalCLookupIO (seq)

structure Initial (v : Visible) (m : Memory) : Prop where
  s : Static v m
  zero : ∀ j, 256 ≤ j → j < 4096 → m j = .byte 0
  drops : ∀ j, 6984 ≤ j → j < 6992 → m j = .byte 0
  free : ∀ j, 8192 ≤ j → j < 8208 → m j = .freed

structure First (v : Visible) (m : Memory) (insert : Nat) : Prop where
  s : Static v m
  zeroTable : Zero m 64 96
  zeroOwners : Zero m 256 608
  current : word v m 864 8 = some 0
  serial : word v m 872 8 = some 0
  tick : word v m 888 8 = some 0
  outside : word v m 880 4 = some 0
  row : word v m 6960 8 = some 1
  drops : word v m 6984 8 = some 0
  flag : word v m 216 8 = some insert
  free : ∀ j, 8192 ≤ j → j < 8208 → m j = .freed

def boot (v : Visible) (order : List (Fin 4)) (count insert refused : Nat) :=
  seq (LocalCTableInit.program order) (beginRow v count insert refused)

variable {v : Visible} {m u : Memory} {order : List (Fin 4)}
  {a n count insert refused : Nat}

private theorem zeroValue (n : Nat) : little (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change 0 + 256 * little (List.replicate n 0) = 0
    rw [ih]

theorem zeroWord (pub : Public v a n) (zero : Zero m a n) : word v m a n = some 0 := by
  rw [LocalCAggregate.publicWord pub (zeroReadable zero)]
  change some (little (LocalCGuardLog.effect m a n).reads) = _
  rw [zeroReads zero,zeroValue]

theorem tableBuilt (p : Policy) (init : Initial v m) (perm : order.Perm [0,1,2,3]) :
    ∃ u, Run v p (LocalCTableInit.program order) m u ∧ Initial v u ∧ Zero u 64 96 := by
  obtain ⟨added,u,es,exec,zero,frame,scratch,_⟩ := LocalCTableInit.checked p perm
    (init.s.pub (by decide)) (init.s.space (by decide))
    (init.s.pub (by decide)) (init.s.space (by decide))
  have map : Mapped m u := by
    intro j hj
    by_cases inTable : 64 ≤ j ∧ j < 160
    · simpa only [Nat.add_sub_of_le inTable.1] using
        (zeroWritable zero (j-64) (by omega))
    by_cases inScratch : 4096 ≤ j ∧ j < 4384
    · simpa only [Nat.add_sub_of_le inScratch.1] using
        (scratch (j-4096) (by omega))
    rw [frame j (by omega) (by omega)]
    exact hj
  refine ⟨u,⟨added,es,exec⟩,⟨init.s.after map,?_,?_,?_⟩,zero⟩
  · intro j lo hi
    exact (frame j (by omega) (by omega)).trans (init.zero j lo hi)
  · intro j lo hi
    exact (frame j (by omega) (by omega)).trans (init.drops j lo hi)
  · intro j lo hi
    exact (frame j (by omega) (by omega)).trans (init.free j lo hi)

theorem booted (p : Policy) (init : Initial v m) (perm : order.Perm [0,1,2,3])
    (start : 1 ≤ count) (limit : count ≤ 35) (flag : insert ≤ 1) (attempt : refused ≤ 2) :
    ∃ u, Run v p (boot v order count insert refused) m u ∧ First v u insert := by
  obtain ⟨t,table,before,zero⟩ := tableBuilt p init perm
  have empty : word v t 864 8 = some 0 := zeroWord (before.s.pub (by decide))
    (fun j hj => before.zero _ (by omega) (by omega))
  obtain ⟨u,row,s,accepted,first,frame⟩ := begun p before.s empty start limit flag attempt
  have fixed (b n : Nat) (lo : 256 ≤ b) (hi : b+n ≤ 4096) : Zero u b n := by
    intro j hj
    rw [frame _ (by simp only [inside]; omega) (by simp only [inside]; omega)
      (by simp only [inside]; omega)]
    exact before.zero _ (by omega) (by omega)
  have scalar (b n : Nat) (lo : 256 ≤ b) (hi : b+n ≤ 4096) : word v u b n = some 0 :=
    zeroWord (s.pub (by omega)) (fixed b n lo hi)
  refine ⟨u,table.thenDo row,⟨s,?_,fixed _ _ (by decide) (by decide),
    scalar _ _ (by decide) (by decide),scalar _ _ (by decide) (by decide),
    scalar _ _ (by decide) (by decide),scalar _ _ (by decide) (by decide),first,
    zeroWord (s.pub (by decide)) ?_,accepted,?_⟩⟩
  · intro j hj
    rw [frame _ (by simp only [inside]; omega) (by simp only [inside]; omega)
      (by simp only [inside]; omega)]
    exact zero j hj
  · intro j hj
    rw [frame _ (by simp only [inside]; omega) (by simp only [inside]; omega)
      (by simp only [inside]; omega)]
    exact before.drops _ (by omega) (by omega)
  · intro j lo hi
    rw [frame _ (by simp only [inside]; omega) (by simp only [inside]; omega)
      (by simp only [inside]; omega)]
    exact before.free j lo hi

def exposed : Visible := fun j => decide (j < 8208)
def startup : Memory := fun j =>
  if j ≥ 8192 then .freed else
  if (256 ≤ j ∧ j < 4096) ∨ (4400 ≤ j ∧ j < 6992) then .byte 0 else .uninit

theorem initial : Initial exposed startup := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    simp [exposed,hi]
  · intro i hi
    simp [startup,Nat.not_le.mpr hi]
    split <;> nofun
  · intro j lo hi
    simp [startup,show ¬j ≥ 8192 by omega,lo,hi]
  · intro j lo hi
    simp [startup,show ¬j ≥ 8192 by omega,show 4400 ≤ j by omega,hi]
  · intro j lo hi
    simp [startup,lo]

run_cmd do
  checkNativeProofAxioms ``zeroWord
  checkNativeProofAxioms ``tableBuilt
  checkNativeProofAxioms ``booted
  checkNativeProofAxioms ``initial

end NativeProof.LocalCPrepare
