import LocalCDirectEnterTable
import LocalCDirectEnterSeed

/-!
An unequal key sharing a slot with the inserted key must advance
exactly once. A missed insertion into this full chain grows to two.
-/
namespace NativeProof.LocalCEnter
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Files Policy matchesFiles)
open LocalCGuardLog (Difference)
open LocalCEntry (firstInsertion Operands Single)
open LocalCHash (bucket)
open LocalCPrepare (clock)
open LocalCLookupIO (seq)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m t : Memory} {f g : Files} {delta : Difference}
  {key query val valuePart incoming : List Byte} {d ptr id j : Nat}

theorem collisionResult (old : Single v m d key) (collision : bucket key = bucket query)
    (different : key ≠ query) (pos : Position m query j)
    (report : Report v t (decision m query 1 j)) :
    Report v t ⟨(bucket query).val,1,1,1,1⟩ := by
  have info : prior m query = ⟨d,1,1⟩ := by rw [prior,← collision,old.result]
  have upper := pos.bound
  rw [info] at upper
  have lower : j ≠ 0 := by
    intro zero
    subst j
    have hit := pos.found (by rw [info]; exact Nat.zero_lt_succ 0)
    rw [LocalCEntry.address,← collision,old.result] at hit
    exact different (old.read.symm.trans hit)
  have index : j = 1 := by
    change j ≤ 1 at upper
    omega
  rw [decision,info,index] at report
  exact report

theorem collision (p : Policy) (o : Order) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5)
    (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (op : Operands v m d ptr id key valuePart incoming)
    (before : LocalCPrepare.First v m 1)
    (size : query.length ≤ 8) (limit : val.length ≤ 8)
    (slot : bucket key = bucket query) (miss : key ≠ query) :
    let q := seq (LocalCEntry.first v d ptr id key valuePart incoming) (LocalCPrepare.pair v query val)
    Checked v p m f g (plain v q o) (observed v q o (clock query val) delta)
      (fun u => Report v u ⟨(bucket query).val,1,1,1,1⟩) := by
  obtain ⟨s,writes,env,old,frame⟩ := firstInsertion p op before.zeroTable before.zeroOwners
  apply afterTable o io fresh different writes (rowAfter before.rowState env frame)
    size limit (by intro impossible; cases impossible) old.table old.external (old.limited 1 query)
  exact fun _ _ => collisionResult old slot miss

namespace Cases
open LocalStdioEffects (initial)
open LocalCLookup.Example (diff)

theorem missed (p : Policy) :
    let q := seq (LocalCEntry.first pub 8216 8208 2 [0] value ids) (LocalCPrepare.pair pub [4] [])
    Checked pub p heap initial initial (plain pub q order)
      (observed pub q order (clock [4] []) diff) (fun t => Report pub t ⟨0,1,1,1,1⟩) :=
  collision (query := [4]) (val := []) p order (fun _ _ => rfl) rfl unequal operands ready
    (by decide) (by decide) rfl (by decide)

theorem growth (p : Policy) :
    let q := seq (LocalCEntry.first pub 8216 8208 2 [0] value ids) (LocalCPrepare.pair pub [4] [])
    ∀ t w es, LocalCEvaluation.Eval p (observed pub q order (clock [4] []) diff)
      heap initial () t w es →
      LocalCTest.word pub t 184 8 = some 1 ∧ LocalCTest.word pub t 224 4 = some 0 ∧
      LocalCTest.word pub t 228 4 = some 1 ∧ LocalCTest.word pub t 232 8 = some 2 := by
  intro q t w es e
  have fields := ((missed p).every.2 t w es e).1
  exact ⟨fields.pos,fields.found,fields.growth,fields.capacity⟩

end Cases

run_cmd do
  checkNativeProofAxioms ``collisionResult
  checkNativeProofAxioms ``collision
  checkNativeProofAxioms ``Cases.missed
  checkNativeProofAxioms ``Cases.growth

end NativeProof.LocalCEnter
