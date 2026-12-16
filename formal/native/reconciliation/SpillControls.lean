import SpillStep
import DeferredRecord

/-!
A changed byte at a reached load cannot pass the same tag check.
This is a property of the proof interpreter. The executable contains
ordinary load/store instructions and no runtime tag checks.
-/
namespace NiuePay.A64.Deferred.Spill.Controls
open NiuePay.Batch Bytes
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {e : Env} {initial before after : Memory} {n : Lengths} {cpu : CPU}
  {k : Nat}

private theorem agrees (ok : check e n before cpu k = true) :
    ∃ w, read64 before (ptr e k) = some w ∧
      word e n (if k == 144 then .desc 7 else cpu.stack k) = some w := by
  unfold check at ok
  cases h : read64 before (ptr e k) with
  | none => rw [h] at ok; contradiction
  | some w =>
    rw [h] at ok
    exact ⟨w, rfl, eq_of_beq ok⟩

def Changed (e : Env) (before after : Memory) (k : Nat) : Prop :=
  ∃ i, i < 8 ∧ after (offset (ptr e k) i) ≠ before (offset (ptr e k) i)

theorem changed (view : View initial e.call e.slice) (hi : k ≤ 144)
    (ok : check e n before cpu k = true) (diff : Changed e before after k) :
    check e n after cpu k = false := by
  obtain ⟨i,lt,ne⟩ := diff
  obtain ⟨w,rd,tag⟩ := agrees ok
  cases h : check e n after cpu k with
  | false => rfl
  | true =>
    obtain ⟨w',rd',tag'⟩ := agrees h
    cases Option.some.inj (tag.symm.trans tag')
    have pos := location view hi
    have room := view.stack.1
    have cap := view.stack.2.1
    have bound : (ptr e k).toNat + 8 ≤ 2^64 := by omega
    have old := Record.stored rd bound i lt
    have new := Record.stored rd' bound i lt
    have idx := offsetExact (p := ptr e k) (k := i) (by omega)
    rw [← idx, BitVec.ofNat_toNat, BitVec.setWidth_eq] at old new
    exact (ne (new.trans old.symm)).elim

theorem single (view : View initial e.call e.slice) (hi : k ≤ 144)
    (ok : check e n before cpu k = true) (diff : Changed e before after k)
    (d : Nat) (noise : Nat → Word) :
    access e n after cpu noise (.ldr d 31 k) = none := by
  simp [access, changed view hi ok diff]

theorem pair (view : View initial e.call e.slice) (hi : k+8 ≤ 144)
    (first : check e n before cpu k = true) (second : check e n before cpu (k+8) = true)
    (diff : Changed e before after k ∨ Changed e before after (k+8))
    (a b : Nat) (noise : Nat → Word) :
    access e n after cpu noise (.ldp a b 31 k) = none := by
  rcases diff with left | right
  · simp [access, changed view (by omega) first left]
  · simp [access, changed view hi second right]

-- Word 6 saves FP/LR. Moving the pair by one word crosses the frame
-- boundary. Replacing x30 by x19 instead changes a stored word, while
-- leaving the two addresses within the private area.
private def save (w : Nat) : Option Value := do
  let base := abi ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
  let t ← transfer (lengths 0) none {base with frame := true} (← decode 6 w)
  return t.stack 136

theorem edits : code 6 = some (.stp 29 30 31 128) ∧
    save 0xa9087bfd = some (.saved 30) ∧
    decode 6 0xa908fbfd = some (.stp 29 30 31 136) ∧ save 0xa908fbfd = none ∧
    decode 6 0xa9084ffd = some (.stp 29 19 31 128) ∧ save 0xa9084ffd = some (.saved 19) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms changed
#print axioms single
#print axioms pair
#print axioms edits
end NiuePay.A64.Deferred.Spill.Controls
