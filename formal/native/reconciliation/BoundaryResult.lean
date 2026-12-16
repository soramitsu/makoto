import BoundaryLoop
import BoundaryImage
import BoundaryReserve

/-!
Tie the checked scalar fragments to the typed caller, the byte
snapshot model and the timed assertion. The producer and allocator
contracts are inputs. The refusal report is observable before the
timed assertion. Only the separate exercise retries a refused suffix.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Boundary
open NiuePay.Batch ColumnMemory
open DeltaStream (Report)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option format.width 200
attribute [local irreducible] record batches Retail.generate Generator.totals execution Image.read

def evaluate (words : List Nat) (noise : Noise) (s : Totals) (rows : List Row) := do
  let c ← Image.read words
  if c = fixed then execution c noise s rows else none

def timed (len : Nat) (o : Report) : Option Totals :=
  if o.code % 256 = 0 ∧ o.accepted = len then some o.totals else none

theorem rejects {words : List Nat} {noise : Noise} {s : Totals} {rows : List Row}
    {o : Report × List Nat} (ok : evaluate words noise s rows = some o) :
    words.length = 290 ∧ Image.fragments words = Image.assemble fixed := by
  apply Image.exactness
  unfold evaluate at ok
  cases eq : Image.read words with
  | none => simp [eq] at ok
  | some c =>
    by_cases same : c = fixed
    · rw [same]
    · simp [eq,same] at ok

variable {rs : List Receipt} {v : Vectors} {b : Bases}

theorem joined (noise : Noise) (size : rs.length < 2^64)
    (space : Allocated v b) (room : roomFor 65535 rs v) (s : Totals) (m : Memory) :
    ∃ o, evaluate Image.caller noise s (rs.map project) =
        some (o,List.range (readEnd 65535 rs.length o)) ∧
      record 65535 b s rs v m = some o ∧ Summary s (rs.map project) o ∧
      (timed rs.length o = some o.totals ↔ o.code = 0) ∧
      (o.code ≠ 0 → timed rs.length o = none ∧
        ∀ w, 0 < w → w ≤ 65535 → ∀ (v' : Vectors) (b' : Bases) (m' : Memory),
          Allocated v' b' → roomFor w (rs.drop o.accepted) v' →
          record w b' o.totals (rs.drop o.accepted) v' m' = some ⟨o.totals,0,o.code⟩) := by
  obtain ⟨o,recorded,post,reads,_⟩ :=
    Projection.result (width := 65535) (by decide) (by decide) space room size s m
  have full := post.complete
  rw [List.length_map] at full
  have small : o.code < 256 := Nat.lt_of_le_of_lt post.codes (by decide)
  have fit : (rs.map project).length < 2^64 := by rw [List.length_map]; exact size
  refine ⟨o,?_,recorded,post,?_,?_⟩
  · simp only [evaluate,Image.matched.1,Option.bind_eq_bind,Option.bind_some,if_true,
      simulated fit,reads]
  · simp [timed,Nat.mod_eq_of_lt small,full]
  · intro bad
    refine ⟨by simp [timed,Nat.mod_eq_of_lt small,bad],?_⟩
    intro w p h v' b' m' newSpace newRoom
    rw [implemented p h newSpace newRoom,List.map_drop]
    rw [implemented (by decide) (by decide) space room] at recorded
    exact retry fit recorded bad p h

/-- The modeled allocation success and release trace agrees with
the control path on every nonempty input, including refusals. -/
theorem allocated (noise : Noise) (size : rs.length < 2^64) (pos : 0 < rs.length)
    (permit : Nat → Bool) (granted : ∀ c, c < 8 → permit c = true)
    (space : Allocated (scratch (request fixed (reg rs.length)).toNat) b)
    (s : Totals) (m : Memory) :
    ∃ o, run 65535 b s rs m permit =
        ⟨columns,columns,true,some (.returned o),columns⟩ ∧
      evaluate Image.caller noise s (rs.map project) =
        some (o,List.range (readEnd 65535 rs.length o)) := by
  rw [(span size pos).1] at space
  obtain ⟨o,ran,_,reads⟩ := success (width := 65535) (by decide) pos granted space size s m
  have fit : (rs.map project).length < 2^64 := by rw [List.length_map]; exact size
  refine ⟨o,ran,?_⟩
  simp only [evaluate,Image.matched.1,Option.bind_eq_bind,Option.bind_some,if_true,
    simulated fit,reads]

theorem retail (i : Generator.Inputs) (noise : Noise) (space : Allocated v b)
    (caps : ∀ c, c < 8 → 65535 ≤ (v c).cap) (m : Memory) :
    let receipts := Retail.generate 1000000 Retail.seed
    ∃ t, Generator.totals i = some t ∧
      evaluate Image.caller noise Plan.blank (receipts.map project) =
        some (⟨t,1000000,0⟩,List.range 1000000) ∧
      timed 1000000 ⟨t,1000000,0⟩ = some t := by
  obtain ⟨t,totals,actual⟩ := Projection.linked i space caps m
  have room : roomFor 65535 (Retail.generate 1000000 Retail.seed) v :=
    fun c h => Nat.le_trans (Nat.min_le_left _ _) (caps c h)
  have size : (Retail.generate 1000000 Retail.seed).length < 2^64 := by
    rw [Retail.count]; decide
  obtain ⟨o,exec,matchRecord,_⟩ := joined noise size space room Plan.blank m
  have same := Option.some.inj (matchRecord.symm.trans actual)
  rw [same] at exec
  rw [Retail.count,readEnd,if_pos rfl] at exec
  exact ⟨t,totals,exec,rfl⟩

#print axioms rejects
#print axioms joined
#print axioms allocated
#print axioms retail
end NiuePay.A64.Deferred.Capture.Projection.Boundary
