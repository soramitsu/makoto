import WordsTailRows0
import WordsTailRows1
import WordsTailRows2
import WordsTailRows3
import Lean
namespace Norito.Release.WordScan
open Norito.Release.Utf8Progress (Reaches rank exits)
open Norito.Release.Utf8Scalar (pack height)
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
def liveRows : List Nat := @0@
theorem checkedTail : (List.range scalarRanks.size).all (validRow scalar scalarRanks) = true := by
  have sparse : (List.range scalarRanks.size).filter (fun i => scalarRanks[i]! != 0) = liveRows := by decide +kernel
  apply List.all_eq_true.mpr
  intro i hi
  by_cases none : scalarRanks[i]?.getD 0 = 0
  · simp [validRow,none]
  · have inside := List.mem_range.mp hi
    have put : i ∈ liveRows := by
      rw [← sparse, List.mem_filter]; refine ⟨hi,?_⟩
      simpa [getElem!_pos scalarRanks i inside,Array.getElem?_eq_getElem inside] using none
    simp only [liveRows,List.mem_cons,List.not_mem_nil,or_false] at put
@1@theorem roots : (List.range 16).all (fun n => n == 0 || (0 < height scalarRanks (pack 286 n 0 0) && height scalarRanks (pack 286 n 0 0) ≤ @3@)) = true := by decide +kernel
theorem scalarReturns (n : Nat) (lo : 0 < n) (hi : n < 16) (byte : Nat → Bool) :
    ∃ dt r, TailRun scalar byte (pack 286 n 0 0) dt r ∧ dt ≤ @3@ := by
  have h := List.all_eq_true.mp roots n (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨pos,bound⟩ := h.resolve_left (by omega)
  obtain ⟨dt,r,done,cap⟩ := tailSound checkedTail pos byte
  exact ⟨dt,r,done,by omega⟩
def entry (first last size : Nat) := Norito.Release.TextImports.wordsPrelude @4@ (raw.extract 0 15).toList first last size
theorem starts (first last size : Nat) (inside : first ≤ last ∧ last ≤ size) :
    entry first last size = some (if first = last then @5@ else @6@) := by
  rcases inside with ⟨lo,hi⟩
  change some (if last < first then @7@ else if size < last then @7@ else
    if last-first != 0 then @6@ else @5@) = _
  simp only [Nat.not_lt.mpr lo, Nat.not_lt.mpr hi, ↓reduceIte]
  by_cases same : first = last
  · simp [same]
  · have positive : last-first ≠ 0 := by omega
    simp [same,positive]
def cost (pc : Nat) := if (raw[(pc-@4@)/4]?.getD 0) &&& 0xffc003ff = 0xf100005f then 2 else 1
theorem nativeReturns (first last size : Nat) (inside : first ≤ last ∧ last ≤ size ∧ size < 2^64)
    (pick : Nat → Nat → Bool) (clobber : Nat → BitVec 64) (byte : Nat → Bool) :
    ∃ pc dt, entry first last size = some pc ∧
      WholeRun decodedTable cost scalar 286 pick clobber byte pc (last-first) dt ∧
      15+dt ≤ @8@*(last-first)+@9@ := by
  let pc := if first = last then @5@ else @6@
  have begun : entry first last size = some pc := starts first last size ⟨inside.1,inside.2.1⟩
  have ranked : Reaches decodedTable (@10@*(last-first)+@10@) pc (last-first) := by
    rw [authenticated]; dsimp [pc]; split <;> rename_i h
    · apply exits table scale safe _ _ _ r@5@ rfl <;> simp [r@5@,rank,scale] <;> omega
    · apply exits table scale safe _ _ _ r@6@ rfl <;> simp [r@6@,rank,scale] <;> omega
  have small : ∀ atPC, cost atPC ≤ 2 := by intro atPC; unfold cost; split <;> decide
  obtain ⟨dt,done,cap⟩ := complete small scalarReturns pick clobber byte ranked
  exact ⟨pc,dt,begun,done,by omega⟩
def bad := raw.set! @11@ @12@
theorem altered : wordDecode bad @4@ @13@ @14@ @15@ = some (.choose @15@ @16@) := by decide +kernel
def follows : List Nat → Bool
  | [] => false | [_] => true | p :: q :: more => match decodedTable p with
    | some r => match Norito.Release.Utf8Progress.eval r.op 64 true 0 with
      | .next dst n => dst == q && n == 64 && follows (q::more) | _ => false
    | none => false
theorem reached : entry 0 64 64 = some @6@ ∧ follows @2@ = true ∧
    ((List.replicate 16 (255 : Nat)).foldl max 0 &&& 128) ≠ 0 := by decide +kernel
def changed p := if p=@15@ then some {r@15@ with op := .choose @15@ @16@} else table p
theorem infinite (fuel : Nat) : ¬ Reaches changed fuel @15@ 64 := by
  induction fuel with | zero => simp [Reaches] | succ n ih =>
    rintro ⟨r,h,all⟩; simp [changed] at h; subst r; exact ih (all true 0)
end Norito.Release.WordScan
open Lean in
run_cmd do
  for n in [``Norito.Release.WordScan.nativeReturns,``Norito.Release.WordScan.infinite,``Norito.Release.WordScan.reached] do
    for ax in ← collectAxioms n do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected dependency {ax}"
#print axioms Norito.Release.WordScan.nativeReturns
