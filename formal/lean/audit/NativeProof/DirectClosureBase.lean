import audit.NativeProof.DirectClosureReceipt

namespace NativeProof.DirectClosureBase
open EvidenceReplay EvidenceWire DirectClosureReceipt

/-- The two archived builds differ in the first canonical member. The goal
digest and ordered matrix data must still be identified by each build. -/
def leading (base : Bytes) : Bytes :=
  ("{" ++ member "base" (hashString base) ++ ",").toUTF8.toList

def replaceBase (old next bytes : Bytes) := leading next ++ bytes.drop (leading old).length

private def remaining (e : Expected) : Bytes :=
  (",".intercalate [member "goal" (hashString e.goal), member "id" (quoted e.id),
      member "profile" (quoted e.profile), member "translation" (quoted "direct"),
      member "weights" "[[1]]"] ++ "}").toUTF8.toList

-- This bridge is file-local in EvidenceRoundtrip.
private theorem bytes_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  let rec go (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    rw [ByteArray.toList.loop]
    split
    next h =>
      have hi : i < bs.data.toList.length := h
      have value : bs.get! i = bs.data.toList[i] := by
        cases bs with
        | mk a =>
          simp [ByteArray.get!,getElem!_pos (c := a) (i := i) h]
          rfl
      rw [go (i+1) (bs.get! i :: r), List.reverse_cons, List.append_assoc, List.singleton_append,
        value, List.getElem_cons_drop]
    next h =>
      have bound : bs.data.toList.length ≤ i := Nat.le_of_not_lt h
      simp [List.drop_eq_nil_of_le bound]
  termination_by bs.size - i
  simpa [ByteArray.toList] using go 0 []

private theorem split_bytes (e : Expected) :
    render (certificate e) = leading e.base ++ remaining e := by
  change (obj [member "base" (hashString e.base), member "goal" (hashString e.goal),
    member "id" (quoted e.id), member "profile" (quoted e.profile),
    member "translation" (quoted "direct"), member "weights" "[[1]]"]).toUTF8.toList = _
  simp [obj, leading, remaining, String.intercalate_cons_cons, String.append_assoc, String.toUTF8_eq_toByteArray,
    String.toByteArray_append, bytes_toList, List.append_assoc]

private theorem packing (e : Expected) (bs : Bytes) :
    canonical (certificate e) = some bs ↔ render (certificate e) = bs ∧ bs.length ≤ EvidenceSource.byteLimit := by
  have good : ((certificate e).weights.all fun row => row.all fun w => w.toNat < 2^63) = true := rfl
  by_cases h : (render (certificate e)).length ≤ EvidenceSource.byteLimit
  · simp only [canonical, good, guard, h, if_true, pure, bind, Option.bind_some, Option.some.injEq]
    exact ⟨fun eq => ⟨eq,eq ▸ h⟩,And.left⟩
  · simp only [canonical, good, guard, h, if_true, if_false, pure, bind, Option.bind_some, failure, Option.bind_none]
    constructor
    · intro bad; cases bad
    · rintro ⟨rfl, cap⟩; exact False.elim (h cap)

theorem canonical_other (e : Expected) (next bytes : Bytes)
    (width : (leading next).length = (leading e.base).length)
    (packed : canonical (certificate e) = some bytes) :
    canonical (certificate {e with base := next}) = some (replaceBase e.base next bytes) := by
  obtain ⟨same,fits⟩ := (packing _ _).mp packed
  rw [← same, split_bytes] at fits ⊢
  apply (packing _ _).mpr
  have switched : render (certificate {e with base := next}) = leading next ++ remaining e := split_bytes _
  simp only [replaceBase, List.drop_left, switched, true_and, List.length_append, width]
  simpa only [List.length_append] using fits

/-- Reuse a checked fallback in the second archive when the entire source
port problem, backend and width agree. Both builds supply their own base. -/
theorem replay_other (backend : Matrix → Weights → Bool) (ps : List Form) (g : Form) (w : Nat)
    (e : Expected) (next bytes : Bytes) (base : e.base.length = 32) (goal : e.goal.length = 32)
    (newBase : next.length = 32) (width : (leading next).length = (leading e.base).length)
    (packed : canonical (certificate e) = some bytes)
    (ok : replayWith backend ps g w e bytes = some ()) :
    replayWith backend ps g w {e with base := next} (replaceBase e.base next bytes) = some () := by
  obtain ⟨c,ms,h,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  have decoded := EvidenceRoundtrip.read_canonical (certificate e) bytes base goal packed
  have eq : c = certificate e := Option.some.inj (h.decoded.symm.trans decoded)
  subst c
  have yes : closes ps g = true := (selected _ _ _ h.regenerated).2
  have mats := h.regenerated
  rw [yes] at mats
  have fixed : regen route (true,w) (certificate e) = some [matrix w] := rfl
  have listEq := Option.some.inj (mats.symm.trans fixed)
  have ran := h.every (matrix w) [1] (by simp [listEq,certificate])
  have other := canonical_other e next bytes width packed
  have fits := ((packing _ _).mp other).2
  exact verifiedWith _ _ _ _ _ _ yes newBase goal fits other ran

end NativeProof.DirectClosureBase
