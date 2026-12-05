import PrefixString
import StringWriter
namespace Norito.Release.StringResults
open Utf8Pack Utf8Complete PrefixString
noncomputable section
open Classical

/-- Execute the validator only when the signed length prefix selected a bounded field. -/
def readExecuted (xs : List B) (pos stop : W) (layout : Fin 3) (v : Bool) : Prop :=
  let r := PrefixNative.entry xs pos.toNat stop.toNat (decide (layout.val ≠ 0))
  let q := word (second r)
  let k := word (first r)
  r.isSome=true → k≤stop-q → Utf8Dispatch.Run xs q.toNat (q+k).toNat v

theorem readString (heap : PrefixPhysical.Heap) (base cap pos stop : W) (layout : Fin 3) :
    let xs := memory heap base cap
    let mode := decide (layout.val≠0)
    let result := stringResult xs pos.toNat stop.toNat mode
    let decoded := PrefixNative.entry xs pos.toNat stop.toNat mode
    (∃ v, readExecuted xs pos stop layout v) ∧
    (∀ v, readExecuted xs pos stop layout v → fromRows layout decoded stop v = PrefixPhysical.record result) ∧
    StringSigned.readPost (source xs) pos.toNat stop.toNat (first result) (second result) mode result.isSome := by
  dsimp only
  refine ⟨?_,fun v h => native heap base cap pos stop layout v h,signed ..⟩
  unfold readExecuted; dsimp only
  obtain ⟨v,run⟩ := Utf8Dispatch.total (memory heap base cap) _ _
  exact ⟨v,fun _ _ => run⟩

/-- The reader returns a three-word indirect result. Its stack scratch is private
    to this execution. The incoming source loan and every other visible address persist. -/
theorem readBytes (heap scratch : PrefixPhysical.Heap) (base cap pos stop dst stack : W)
    (privateSize : Nat) (layout : Fin 3)
    (inputOutput : base.toNat+cap.toNat≤dst.toNat ∨ dst.toNat+24≤base.toNat)
    (inputPrivate : base.toNat+cap.toNat≤stack.toNat ∨ stack.toNat+privateSize≤base.toNat)
    (v : Bool) (run : readExecuted (memory heap base cap) pos stop layout v) :
    let xs := memory heap base cap
    let mode := decide (layout.val≠0)
    let spec := stringResult xs pos.toNat stop.toNat mode
    let got := fromRows layout (PrefixNative.entry xs pos.toNat stop.toNat mode) stop v
    let after := PrefixPhysical.written heap scratch dst.toNat stack.toNat privateSize got
    (∀ i<24, after (dst.toNat+i)=PrefixPhysical.byte (PrefixPhysical.record spec) i) ∧
    (∀ i<cap.toNat, after (base.toNat+i)=heap (base.toNat+i)) ∧
    ∀ a, (a<dst.toNat ∨ dst.toNat+24≤a) → (a<stack.toNat ∨ stack.toNat+privateSize≤a) → after a=heap a := by
  dsimp only
  rw [(readString heap base cap pos stop layout).2.1 v run]
  exact ⟨fun _ hi => PrefixPhysical.destination _ _ _ _ _ _ hi,
    fun _ hi => PrefixPhysical.outside _ _ _ _ _ _ (by omega) (by omega),
    fun _ => PrefixPhysical.outside _ _ _ _ _ _⟩

theorem writeString (heap : SpanHeap.Heap) (dst cap pos src n : W) (layout : Fin 3)
    (mapped : dst.toNat+cap.toNat<2^64 ∧ src.toNat+n.toNat<2^64)
    (separate : src.toNat+n.toNat≤dst.toNat ∨ dst.toNat+cap.toNat≤src.toNat) :
    let xs := memory heap src n
    let mode := decide (layout.val≠0)
    let put := SpanWriter.machine heap dst cap pos src n mode
    (∃ v, Utf8Dispatch.Run xs 0 n.toNat v) ∧
    ∀ v, Utf8Dispatch.Run xs 0 n.toNat v →
      let r := StringWriter.selected heap put v
      let row := Utf8Callers.writeRow layout put.ok v
      Utf8Callers.writeReply row put.next = ((if r.ok then (1 : W) else 0) ++ r.next) ∧
      (if row.testBit 1 then put.after else heap) = r.after ∧
      StringSigned.writePost (SpanHeap.view heap dst cap) (SpanHeap.view r.after dst cap) (source xs)
        pos.toNat r.next.toNat mode r.ok ∧
      (r.ok=false → r.next=0 ∧ r.after=heap) ∧
      ∀ p, (p<dst.toNat+pos.toNat ∨ dst.toNat+r.next.toNat≤p) → r.after p=heap p := by
  exact ⟨Utf8Dispatch.total .., fun _ run => StringWriter.verified _ _ _ _ _ _ _ mapped separate run⟩

end
open Lean in
run_cmd do
  let utf ← collectAxioms ``Utf8Complete.validator
  let fixed ← collectAxioms ``PrefixImage.releaseFixedValue
  for th in [``readString, ``readBytes, ``writeString, ``PrefixString.privateSigned, ``PrefixPhysical.returned] do
    for ax in ← collectAxioms th do
      unless utf.contains ax || fixed.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected string theorem axiom {ax}"
#print axioms readString
#print axioms writeString
end Norito.Release.StringResults
