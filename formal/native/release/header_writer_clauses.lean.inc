import HeaderWriterLink
namespace Norito.Release.HeaderWriter
open Norito.Release.HeaderContract MakotoPkg.m_frame MakotoPkg.m_payload

SIGNED_POST

theorem exactPrivatePost (xs ys out : List Byte) (l : T_Layout) (s : Nat) (n : BitVec 64)
    (checked : signedOutput xs ys out l s n) :
    privatePost (asSource xs) (asSource out) (asSource ys) l s n.toNat := by
  obtain ⟨metadata,declared,decoded,pad,bytes,writes⟩ := checked
  refine ⟨⟨metadata,declared⟩,⟨decoded,pad⟩,?_,writes⟩
  intro i ⟨lo,hi⟩
  rw [← Int.toNat_of_nonneg lo,show (23:Int)+↑i.toNat = ((23+i.toNat : Nat) : Int) by omega, atByte_source,bytes _ (by omega)]
  have exponent : (max i 0 * 8).toNat = i.toNat * 8 := by omega
  simp [exponent,Makoto.pow2,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Int.natCast_emod,
    Int.natCast_ediv,Int.natCast_pow]

theorem sealNonePost (l : T_Layout) (arg a cap out schema src sch sl n : BitVec 64) (xs ys : List Byte)
    (capABI : xs.length = cap.toNat) (schemaABI : ys.length = sch.toNat)
    (abi : arg.setWidth 32 = Norito.Release.FramePrimitives.layout l) (valid : SealWriterRefusal.valid out schema cap sch arg = true)
    (none : (SealWriterRefusal.observed out cap sch n a arg).2.1 = 0) (effects : List Byte → List Byte) :
    sealNone (asSource xs) (asSource (applyCalls (SealWriterRefusal.observed out cap sch n a arg).2.2 effects xs)) (asSource ys) l a.toNat n.toNat := by
  obtain ⟨_,yes,no⟩ := sealResult l arg a cap out schema src sch sl n abi valid
  have rejected : ¬ sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) n.toNat := by
    intro h; have bad := (yes h).1; rw [none] at bad; contradiction
  rw [(no rejected).2.2 _ effects xs]
  exact ⟨rfl,by simpa [Makoto.Seq.len,asSource,capABI,schemaABI] using rejected⟩

theorem copyNonePost (l : T_Layout) (arg a cap out schema src sch sl n : BitVec 64) (xs ys zs : List Byte)
    (capABI : xs.length = cap.toNat) (schemaABI : ys.length = sch.toNat) (srcABI : zs.length = sl.toNat)
    (abi : arg.setWidth 32 = Norito.Release.FramePrimitives.layout l) (valid : CopyWriterRefusal.valid out schema src cap sch sl arg = true)
    (none : (CopyWriterRefusal.observed out src cap sch sl n a arg).2.1 = 0) (effects : List Byte → List Byte) :
    copyNone (asSource xs) (asSource (applyCalls (CopyWriterRefusal.observed out src cap sch sl n a arg).2.2 effects xs)) (asSource ys) (asSource zs) l a.toNat n.toNat := by
  obtain ⟨_,yes,no⟩ := copyResult l arg a cap out schema src sch sl n abi valid
  let fits := sf_fits cap.toNat sch.toNat (sf_offset l a.toNat) (sf_offset l a.toNat + n.toNat)
  have rejected : ¬ (n.toNat ≤ sl.toNat ∧ fits) := by
    intro h; have bad := (yes h).1; rw [none] at bad; contradiction
  rw [(no rejected).2.2 _ effects xs]
  unfold copyNone
  simp only [Makoto.Seq.len,asSource,List.length_map,capABI,schemaABI,srcABI]
  refine ⟨True.intro,?_⟩
  by_cases use : n.toNat ≤ sl.toNat
  · exact Or.inr (fun f => rejected ⟨use,f⟩)
  · exact Or.inl (by omega)
theorem plainPost (od sd out schema : BitVec 64) (packed : BitVec 128) (cap reg start n : BitVec 64)
    (xs ys : List Byte) (mem : BitVec 64 → Byte) (l : T_Layout) (capABI : xs.length = cap.toNat) (schemaABI : ys.length = 16)
    (layoutABI : tag l = reg.toNat) (memoryABI : represented xs ys mem out packed) (valid : HeaderSlotPlain.domain od sd out schema packed cap reg start n = true) :
    ∃ post : List Byte, privatePost (asSource xs) (asSource post) (asSource ys) l start.toNat n.toNat ∧
      (∀ p, WrittenPlain.observed od sd out schema packed cap reg start n p (mem p) =
      (if (p-out).toNat < xs.length then atByte post (p-out).toNat else mem p)) ∧
      HeaderSlotPlain.guards od sd out schema packed cap reg start n = true ∧ (HeaderSlotPlain.windows od sd out schema packed cap reg start n).all (HeaderSlotPlain.fits out cap) = true := by
  obtain ⟨checked,bytes,guards,windows⟩ := linkedPlain od sd out schema packed cap reg start n xs ys mem l capABI schemaABI layoutABI memoryABI valid
  exact ⟨_,exactPrivatePost _ _ _ _ _ _ checked,bytes,guards,windows⟩

theorem paddedPost (od sd out schema : BitVec 64) (packed : BitVec 128) (cap reg start n : BitVec 64)
    (xs ys : List Byte) (mem : BitVec 64 → Byte) (l : T_Layout) (capABI : xs.length = cap.toNat) (schemaABI : ys.length = 16)
    (layoutABI : tag l = reg.toNat) (memoryABI : represented xs ys mem out packed) (valid : HeaderSlotPadded.domain od sd out schema packed cap reg start n = true) :
    ∃ post : List Byte, privatePost (asSource xs) (asSource post) (asSource ys) l start.toNat n.toNat ∧
      (∀ p, WrittenPadded.observed od sd out schema packed cap reg start n p (mem p) =
      (if (p-out).toNat < xs.length then atByte post (p-out).toNat else mem p)) ∧
      HeaderSlotPadded.guards od sd out schema packed cap reg start n = true ∧ (HeaderSlotPadded.windows od sd out schema packed cap reg start n).all (HeaderSlotPadded.fits out cap) = true := by
  obtain ⟨checked,bytes,guards,windows⟩ := linkedPadded od sd out schema packed cap reg start n xs ys mem l capABI schemaABI layoutABI memoryABI valid
  exact ⟨_,exactPrivatePost _ _ _ _ _ _ checked,bytes,guards,windows⟩
end Norito.Release.HeaderWriter

open Lean in
run_cmd do
  let leaves := #[`WrittenPlain.nativeByte, `WrittenPadded.nativeByte, `HeaderWordStore.normal,
    `HeaderSlotPlain.checked, `HeaderSlotPadded.checked, `HeaderStoreWordBits.assembled,
    `SealWriterRefusal.outcome, `CopyWriterRefusal.outcome, `Norito.Release.FramePrimitives.offsetCorrect]
  let mut allowed := #[`propext,`Quot.sound,`Classical.choice]
  for leaf in leaves do
    for ax in ← collectAxioms leaf do allowed := allowed.push ax
  for th in #[`Norito.Release.HeaderWriter.plainPost,
      `Norito.Release.HeaderWriter.paddedPost, `Norito.Release.HeaderWriter.sealNonePost,
      `Norito.Release.HeaderWriter.copyNonePost,`Norito.Release.HeaderWriter.sealResult,`Norito.Release.HeaderWriter.copyResult] do
    for ax in ← collectAxioms th do
      unless allowed.contains ax do throwError "unexpected writer proof dependency {ax}"
    logInfo "{th}: checked"

