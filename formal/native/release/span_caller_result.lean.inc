import SpanWriter
namespace Norito.Release.SpanCaller
open SpanHeap
open MakotoPkg.m_payload (T_Layout)

SIGNED

def sourceLayout (l : Fin 3) : T_Layout :=
  if l.val=0 then .v_Fixed else if l.val=1 then .v_Compact else .v_Dense

/-- Each row records the span-helper mode, returned tag and symbolic successor cursor. -/
def rows : Array Nat := #ROWS

def row (bytes : Bool) (l : Fin 3) (ok : Bool) :=
  rows[(bytes.toNat*3+l.val)*2+ok.toNat]!

def mode (bytes : Bool) (l : Fin 3) := (row bytes l false).testBit 2

theorem forwarding : ∀ (bytes : Bool) (l : Fin 3) (ok : Bool),
    (row bytes l ok).testBit 2 = mode bytes l ∧
    (row bytes l ok).testBit 0 = ok ∧ (row bytes l ok).testBit 1 = ok := by decide

theorem layout : ∀ (bytes : Bool) (l : Fin 3),
    mode bytes l = (if bytes then decide (sourceLayout l = .v_Dense)
                    else decide (sourceLayout l ≠ .v_Fixed)) := by decide

def pair (row : Nat) (next : W) : BitVec 128 :=
  (if row.testBit 0 then (1:W) else 0) ++ (if row.testBit 1 then next else 0)

theorem verified (bytes : Bool) (l : Fin 3) (heap : Heap) (dst cap pos src n : W)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let m := mode bytes l
    let r := SpanWriter.machine heap dst cap pos src n m
    pair (row bytes l r.ok) r.next = ((if r.ok then (1:W) else 0) ++ r.next) ∧
    (if bytes then write_bytes else write_field)
      (view heap dst cap) (view r.after dst cap) (view heap src n) pos.toNat r.next.toNat (sourceLayout l) r.ok ∧
    (r.ok=true ↔ pos.toNat+SpanRows.machineWidth m n.toNat+n.toNat≤cap.toNat) ∧
    (r.ok=false → r.next=0 ∧ r.after=heap) ∧
    ∀ p, p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p → r.after p=heap p := by
  dsimp only
  let m := mode bytes l
  let r := SpanWriter.machine heap dst cap pos src n m
  obtain ⟨post,room,failed,_,outside⟩ := SpanWriter.verified heap dst cap pos src n m mapped separate
  change SpanWriter.signedPost _ (view r.after dst cap) _ _ r.next.toNat m r.ok at post
  have regs := (forwarding bytes l r.ok).2
  refine ⟨?_,?_,room,failed,outside⟩
  · change pair (row bytes l r.ok) r.next = _
    rw [pair,regs.1,regs.2]
    cases h : r.ok with
    | true => rfl
    | false => rw [(failed h).1];rfl
  · change (if bytes then write_bytes else write_field) _ (view r.after dst cap) _ _ r.next.toNat _ r.ok
    have selected := layout bytes l
    change m = _ at selected
    cases bytes <;> simp only [Bool.false_eq_true,if_false,if_true] at selected ⊢ <;>
      unfold SpanWriter.signedPost at post <;> rw [selected] at post <;> exact post

open Lean in
run_cmd do
  for ax in ← collectAxioms ``verified do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected span caller axiom {ax}"
#print axioms verified
end Norito.Release.SpanCaller
