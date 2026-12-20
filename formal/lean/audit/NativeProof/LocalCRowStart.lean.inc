import LocalCRowGuard
import LocalCRowState

/-!
Execute ++row and the caller's next test. The specialized continuation
requires the actual comparison to take its selected branch. A finished
history consumes no second command. Otherwise the next two successful
conversions set insert and refused_at before incoming is cleared.
-/
namespace NativeProof.LocalCRow
open LocalCFrame (Visible Memory inside)
open LocalCEvaluation (Policy)
open LocalCPrepare (Static Run flags flagsSet Same)
open LocalCRowGuard (step stepOK)
open LocalCLookupIO (seq)
open LocalCTest (word)

def advance (v : Visible) (order : Bool) (rows ins r : Nat) :=
  seq (step v order (decide (2 ≤ rows))) (if 2 ≤ rows then flags v ins r else .done ())

variable {v : Visible} {m : Memory} {rows ins r : Nat}

theorem advanced (p : Policy) (order : Bool) (s : Static v m)
    (row : word v m 6960 8 = some 1) (total : word v m 6968 8 = some rows)
    (ok : 2 ≤ rows → ins ≤ 1 ∧ r ≤ 2) :
    ∃ z, Run v p (advance v order rows ins r) m z ∧ Branch v m z rows ins r := by
  obtain ⟨u,run,update⟩ := stepOK p order row total
  have next := s.after update.map
  have saved := (update.keep (b := 6968) (n := 8) (by decide)).wordAt total
  have keep (j : Nat) (h : Outside j) : u j = m j := by
    unfold Outside at h
    exact update.frame _ (by simp only [inside];omega)
  unfold advance
  by_cases again : 2 ≤ rows
  · rw [if_pos again]
    obtain ⟨z,read,sz,insert,refused,zero,frame⟩ :=
      flagsSet p next (ok again).1 (ok again).2
    have old (a : Nat) (lo : 6960 ≤ a) (hi : a+8 ≤ 6976) : Same u z a 8 := by
      intro j hj
      apply frame <;> simp only [inside] <;> omega
    refine ⟨z,run.thenDo read,sz,?_, (old 6960 (by decide) (by decide)).wordAt update.got,
      (old 6968 (by decide) (by decide)).wordAt saved,fun h => by omega,
      fun _ => ⟨insert,refused,zero⟩⟩
    intro j h
    rw [frame,keep j h]
    all_goals unfold Outside at h; simp only [inside];omega
  · rw [if_neg again]
    exact ⟨u,run.thenDo Run.skip,next,keep,update.got,saved,fun _ => update,fun h => (again h).elim⟩

run_cmd checkNativeProofAxioms ``advanced

end NativeProof.LocalCRow
