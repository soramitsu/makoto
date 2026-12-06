import SpanWriter

namespace Norito.Release.SpanTransfer
open SpanHeap

abbrev Callee := Bool → Heap → W → Bool × W × Heap

def invoke (dst cap src n : W) : Callee := fun compact heap pos =>
  let r := SpanWriter.machine heap dst cap pos src n compact
  (r.ok, r.next, r.after)

def payloadBytes (before after : Heap) (dst pos src n : W) (compact : Bool) : Prop :=
  let w := SpanRows.machineWidth compact n.toNat
  (∀ j, j < w → (after (dst.toNat + pos.toNat + j)).toNat = SpanPrefix.digit compact n.toNat j) ∧
  (∀ j, j < n.toNat → after (dst.toNat + pos.toNat + w + j) = before (src.toNat + j))

theorem calleeBytes (heap : Heap) (dst cap pos src n : W) (compact : Bool)
    (mapped : dst.toNat + cap.toNat < 2^64 ∧ src.toNat + n.toNat < 2^64)
    (separate : src.toNat + n.toNat ≤ dst.toNat ∨ dst.toNat + cap.toNat ≤ src.toNat)
    (ok : (SpanWriter.machine heap dst cap pos src n compact).ok = true) :
    payloadBytes heap (SpanWriter.machine heap dst cap pos src n compact).after dst pos src n compact := by
  let w := SpanRows.machineWidth compact n.toNat
  have room : pos.toNat+w+n.toNat ≤ cap.toNat :=
    (SpanWriter.verified heap dst cap pos src n compact mapped separate).2.1.mp ok
  by_cases admitted : SpanWriter.admits cap pos (BitVec.ofNat 64 w) n
  · dsimp [w] at admitted
    simp only [SpanWriter.machine, admitted, if_true]
    constructor
    · intro j small
      rw [headByte small]
      exact SpanRows.exactByte compact n.toNat j n.isLt small
    · intro j small
      apply copyByte small
      change src.toNat + n.toNat ≤ dst.toNat+pos.toNat ∨ dst.toNat+pos.toNat+w ≤ src.toNat
      omega
  · dsimp [w] at admitted
    simp [SpanWriter.machine, admitted] at ok

ENTRY_THEOREMS

/-- A zero-length slice still overwrites the length prefix and advances the cursor. -/
theorem wrongHeapAndCursor :
    let before : Heap := fun _ => 255
    let observed := fieldNative (0 : Fin 3) false false before 0 (invoke 0 8 64 0)
    observed.2.2.2.2 0 ≠ before 0 ∧ observed.1 ≠ 0 := by decide +kernel

/-- Exchanging the compact and fixed ABI choices changes this same caller at a real capacity boundary. -/
theorem exchangedMode :
    let before : Heap := fun _ => 255
    let correct := fieldNative (0 : Fin 3) false false before 0 (invoke 0 1 64 0)
    let wrong := fieldNative (0 : Fin 3) false false before 0 (fun m => invoke 0 1 64 0 (!m))
    correct.2.1 ≠ wrong.2.1 ∧ correct.2.2.2.2 0 ≠ wrong.2.2.2.2 0 := by decide +kernel

open Lean in
run_cmd do
  for th in [``fieldConcrete,``bytesConcrete,``wrongHeapAndCursor,``exchangedMode] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected heap-transfer axiom {ax}"
end Norito.Release.SpanTransfer
