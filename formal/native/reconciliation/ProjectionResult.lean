import ProjectionExecute
import SeedIsolation

/-!
Compare the direct caller to the earlier million-receipt capture. The
arbitrary-input statement covers successful reservations, both paths
through the linked batch, refusals, and the producer's read-ahead.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch ColumnMemory
open DeltaStream (Report observe)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
attribute [local irreducible] Retail.generate record stream observe batches
  Generator.execute Generator.totals

variable {rs : List Receipt} {v : Vectors} {b : Bases} {width : Nat}

theorem result (positive : 0 < width) (limit : width ≤ 65535)
    (space : Allocated v b) (room : roomFor width rs v)
    (size : rs.length < 2^64) (s : Totals) (m : Memory) :
    ∃ o, record width b s rs v m = some o ∧ Summary s (rs.map project) o ∧
      batches width s (rs.map project) = some (o,List.range (readEnd width rs.length o)) ∧
      ∀ other, 0 < other → other ≤ 65535 → o.code ≠ 0 →
        roomFor other (rs.drop o.accepted) v →
        record other b o.totals (rs.drop o.accepted) v m = some ⟨o.totals,0,o.code⟩ := by
  have length : (rs.map project).length < 2^64 := by rw [List.length_map]; exact size
  have ran := streamEq positive limit s (rs.map project)
  have reads := readTrace positive limit length ran
  rw [List.length_map] at reads
  refine ⟨_, (implemented positive limit space room s m).trans ran,
    summary length ran, reads, ?_⟩
  intro other pos small bad storage
  rw [implemented pos small space storage, List.map_drop]
  exact retry length ran bad pos small

theorem sameInput {rs' : List Receipt} {v' : Vectors} {b' : Bases} {other : Nat}
    (space : Allocated v b) (room : roomFor width rs v)
    (space' : Allocated v' b') (room' : roomFor other rs' v')
    (left : 0 < width ∧ width ≤ 65535) (right : 0 < other ∧ other ≤ 65535)
    (same : rs.map project = rs'.map project) (s : Totals) (m m' : Memory) :
    record width b s rs v m = record other b' s rs' v' m' := by
  rw [implemented left.1 left.2 space room, implemented right.1 right.2 space' room',
    streamEq left.1 left.2, streamEq right.1 right.2, same]

private theorem millionRows {rows : List Row} (size : rows.length = 1000000)
    (valid : ∀ r ∈ rows, r.valid) {t : Totals}
    (sums : Sums Plan.blank t (fun w => (rows.map w).sum)) :
    observe Plan.blank 0 rows = ⟨t,1000000,0⟩ := by
  have good : (observe Plan.blank 0 rows).code = 0 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨r,found,wrong,_⟩ := (Prefix.refused size bad).next
    exact wrong (valid r (List.mem_of_getElem? found))
  have post := summary (by rw [size]; decide : rows.length < 2^64) (streamed Plan.blank rows)
  have all := post.complete.mp good
  have balances := post.sums
  rw [all,List.take_length] at balances
  have eq := Generator.uniqueTotals balances sums
  have full := all.trans size
  generalize observe Plan.blank 0 rows = o at good full eq ⊢
  cases o
  simp only [Report.mk.injEq]
  exact ⟨eq,full,good⟩

/-- Equality of the returned tuple with the measured path in the
linked model. Old scratch and both layouts are independent. -/
theorem linked (i : Generator.Inputs) (space : Allocated v b)
    (caps : ∀ c, c < 8 → 65535 ≤ (v c).cap) (m : Memory) :
    ∃ t, Generator.totals i = some t ∧
      record 65535 b Plan.blank (Retail.generate 1000000 Retail.seed) v m =
        some ⟨t,1000000,0⟩ := by
  obtain ⟨_,_,_,t,_,ok,tuple,sums,_⟩ :=
    Generator.linked i.space i.state i.old i.regs i.slide i.noise
  refine ⟨t,?_,?_⟩
  · rw [Generator.totals,Generator.result,ok]
    exact tuple
  · have room : roomFor 65535 (Retail.generate 1000000 Retail.seed) v :=
      fun c hc => Nat.le_trans (Nat.min_le_left _ _) (caps c hc)
    rw [implemented (by decide) (by decide) space room, streamed]
    apply congrArg some
    apply millionRows _ _ sums
    · rw [List.length_map,Retail.count]
    · intro row member
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp member
      exact (validEq r).mpr (Retail.allValid _ _ r hr)

theorem bounds :
    passes 65535 1000000 = 16 ∧ 1000000 - 15*65535 = 16975 ∧
    (2*65535 + 6*8*65535 : Nat) = 3276750 ∧
    (160*1000000 + 50*1048576 : Nat) = 212428800 := by decide

#print axioms result
#print axioms sameInput
#print axioms linked
#print axioms bounds
end NiuePay.A64.Deferred.Capture.Projection
