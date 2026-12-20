import LocalCReuseObject

/-!
The compound literal in fresh zeros every unused original byte and the
claimed flag. The fill writes the original prefix, the payload, the
incoming ID and the two-word lengths plus pointer. Keep the assigned
block header and event even when the address was used by the other
argument in the preceding row.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte Cell window inside)
open LocalCPrepare (Static block event fields image Mapped Same readableSpace Target)
open LocalCRegrant (Allocated Counts)
open LocalCInput (Done)
open LocalCMove (Writable)
open LocalCTest (word)

variable {v : Visible} {m t u : Memory} {i s a id dst : Nat} {xs : List Byte}

abbrev Filled (v : Visible) (m u : Memory) (i s a id dst : Nat) (xs : List Byte) :=
  Done v m u (block i) id dst a (s+1) xs

theorem mapped (w : Filled v t u i s a id dst xs) : Mapped t u := by
  intro j hj
  have now {b n : Nat} (hit : inside ⟨b,n⟩ j) (ok : Writable u b n) : u j ≠ .freed := by
    change b ≤ j ∧ j < b+n at hit
    simpa only [Nat.add_sub_of_le hit.1] using ok (j-b) (by omega)
  by_cases orig : inside ⟨block i+24,xs.length⟩ j
  · exact now orig (readableSpace w.original)
  by_cases hp : inside ⟨a,xs.length⟩ j
  · exact now hp (readableSpace w.bytes)
  by_cases ids : inside ⟨id,8⟩ j
  · exact now ids (LocalCHash.wordWritable w.identity)
  by_cases desc : inside ⟨dst,24⟩ j
  · exact now desc (readableSpace w.live)
  rwa [w.frame j orig hp ids desc]

theorem tailZero {n : Nat} (h : Allocated v m t i s a n) (j : Nat) (hi : j < 12) :
    t (block i+24+j) = .byte 0 := by
  have eq := congrArg (fun bs => bs[24+j]?) h.header
  have width : (LocalCHash.encode a ++ LocalCHash.encode n ++ LocalCHash.encode (s+1)).length = 24 := by
    simp [LocalCHash.encodeSize]
  simp only [image,List.getElem?_map,List.getElem?_append_right
    (show (LocalCHash.encode a ++ LocalCHash.encode n ++ LocalCHash.encode (s+1)).length ≤ 24+j
      by omega)] at eq
  simp only [width,Nat.add_sub_cancel_left,List.getElem?_replicate,if_pos hi] at eq
  simpa [window,Nat.add_assoc,show 24+j < 36 by omega,hi] using eq

theorem filled (h : Allocated v m t i s a xs.length) (idx : i < 2)
    (lo : 8192 ≤ a) (size : xs.length ≤ 8) (target : Target id dst)
    (w : Filled v t u i s a id dst xs)
    (original : window u ⟨block i+24,xs.length⟩ = xs.map Cell.byte) :
    Active v u i s a xs := by
  obtain ⟨⟨low,high⟩,loc⟩ := target
  have keep {b n : Nat} (range : 896 ≤ b ∧ b+n ≤ 6992)
      (apart : b+n ≤ block i+24 ∨ block i+24+xs.length ≤ b) : Same t u b n := by
    intro j hj
    apply w.frame <;> simp only [inside] <;> omega
  have log : Same t u (event i) 1 := keep (by unfold event;omega) (by unfold event block;omega)
  have body : LocalCHash.Same t u (event i+8) 24 :=
    keep (by unfold event;omega) (by unfold event block;omega)
  refine ⟨⟨(keep (by unfold block;omega) (by omega)).wordAt h.registered.pointer,
    (keep (by unfold block;omega) (by omega)).wordAt h.registered.size,
    (keep (by unfold block;omega) (by omega)).wordAt h.registered.identity⟩,
    ⟨(log 0 (by decide)).trans h.entry.tag,body.image.trans h.entry.data⟩, original,?_⟩
  intro j hj endAt
  have same : Same t u (block i+24+j) 1 := keep (by unfold block;omega) (by omega)
  exact (same 0 (by decide)).trans (tailZero h j endAt)

theorem countsAfter (old : Counts v t i s) (place : Place a xs) (target : Target id dst)
    {k serial : Nat} (w : Filled v t u k serial a id dst xs) : Counts v u i s := by
  obtain ⟨⟨low,high⟩,loc⟩ := target
  have keep {b n : Nat} (range : 864 ≤ b ∧ b+n ≤ 896) : Same t u b n := by
    intro j hj
    apply w.frame
    · simp only [inside,block]; omega
    · by_cases ne : xs = []
      · simp [ne,inside]
      · have lo := (place.range ne).1
        simp only [inside]; omega
    all_goals simp only [inside];omega
  exact ⟨old.stat.after (mapped w),(keep (by decide)).wordAt old.live,
    (keep (by decide)).wordAt old.serial,(keep (by decide)).wordAt old.tick⟩

run_cmd do
  checkNativeProofAxioms ``mapped
  checkNativeProofAxioms ``tailZero
  checkNativeProofAxioms ``filled
  checkNativeProofAxioms ``countsAfter

end NativeProof.LocalCReuse
