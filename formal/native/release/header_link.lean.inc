import HeaderObserved
import HeaderContracts
import StreamingHeader
namespace Norito.Release.HeaderContract
open MakotoPkg.m_frame

theorem boundedPost_eq (x y : List Int) (m : Int) (r : Option T_Header) :
    boundedPost x y m r ↔ specified x y m r := by
  cases r <;> simp [boundedPost,specified,and_assoc]

theorem defaultPost_implies (x y : List Int) (r : Option T_Header) :
    defaultPost x y r → specified x y 67108864 r := by
  cases r <;> simp only [defaultPost,specified,sf_metadata] <;> grind

/-- Every path reaches the indirect return, and all 32 bytes of that return encode the unique source result. -/
theorem linkedBounded (xs ys : List Byte) (m : Word) (hx : xs.length < 2^64) (hy : ys.length < 2^64) :
    observed (atByte xs) (atByte ys) (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) m =
      (true, encode (sourceResult xs ys m.toNat)) := by
  have checked := observedAgrees (atByte xs) (atByte ys) (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) m
  have ⟨covered,returned⟩ := Bool.and_eq_true_iff.mp checked
  apply Prod.ext
  · exact covered
  · exact (beq_iff_eq.mp (of_decide_eq_true returned)).trans (wire_source _ _ _ hx hy)

theorem boundedSourceReturn (xs ys : List Byte) (m : Word) (hx : xs.length < 2^64) (hy : ys.length < 2^64)
    (r : Option T_Header) (post : boundedPost (asSource xs) (asSource ys) m.toNat r) :
    observed (atByte xs) (atByte ys) (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) m = (true,encode r) := by
  rw [uniqueSource _ _ _ _ ((boundedPost_eq _ _ _ _).mp post)]
  exact linkedBounded xs ys m hx hy

theorem boundedDecoded (xs ys : List Byte) (m : Word) (hx : xs.length < 2^64) (hy : ys.length < 2^64) :
    decode (observed (atByte xs) (atByte ys) (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) m).2 =
      sourceResult xs ys m.toNat := by rw [linkedBounded _ _ _ hx hy]; exact decodeSource _ _ _

def wrapperReply (xs ys : List Byte) : Option (Bool × Reply) := do
  let (dest,limit) ← StreamingHeader.defaultTarget WRAPPER_PC StreamingHeader.wrapper
  guard (dest = HEADER_PC)
  pure (observed (atByte xs) (atByte ys) (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 ys.length) (BitVec.ofNat 64 limit))

/-- Decode the actual public tail branch and its immediate, then read the native Option as a source Header. -/
theorem defaultDecoded (xs ys : List Byte) (hx : xs.length < 2^64) (hy : ys.length < 2^64) :
    (wrapperReply xs ys).map (fun z => decode z.2) = some (sourceResult xs ys 67108864) := by
  unfold wrapperReply
  rw [StreamingHeader.wrapperBinds]
  change some (decode (observed _ _ _ _ (67108864 : Word)).2) = _
  rw [boundedDecoded xs ys (67108864 : Word) hx hy]; rfl

theorem defaultSourceReturn (xs ys : List Byte) (hx : xs.length < 2^64) (hy : ys.length < 2^64)
    (r : Option T_Header) (post : defaultPost (asSource xs) (asSource ys) r) :
    (wrapperReply xs ys).map (fun z => decode z.2) = some r := by
  rw [uniqueSource _ _ _ _ (defaultPost_implies _ _ _ post)]
  exact defaultDecoded _ _ hx hy

end Norito.Release.HeaderContract
open Lean in
run_cmd do
  for th in [``Norito.Release.HeaderContract.boundedDecoded, ``Norito.Release.HeaderContract.defaultSourceReturn,
             ``Norito.Release.HeaderContract.boundedSourceReturn] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Quot.sound,`Classical.choice].contains ax ||
          ax.toString.startsWith "Norito.Release.HeaderContract.observedAgrees._native.bv_decide.ax_" do
        throwError "unexpected axiom {ax}"
#print axioms Norito.Release.HeaderContract.defaultSourceReturn
