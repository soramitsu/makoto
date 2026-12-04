import FrameSuccessClauses
import FrameSealActions
import FrameCopyActions
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace Norito.Release.FrameSuccess
open Norito.Release Norito.Release.HeaderContract MakotoPkg.m_frame MakotoPkg.m_payload
abbrev Mem := Word → Byte

/-- Caller-owned locations only. Hardware ABI private call frames are separate from these loans. -/
def view (xs : List Byte) (outside : Mem) : Mem := fun j =>
  if j.toNat < xs.length then atByte xs j.toNat else outside j

private theorem beyond (p q tail : List Byte) (same : p.length = q.length) (i : Nat) (far : p.length ≤ i) :
    atByte (p++tail) i = atByte (q++tail) i := by
  let ix := i-p.length
  have eq : i = p.length+ix := by dsimp [ix];omega
  rw [eq,appendRight,same,appendRight]

private theorem schemaWire (f g : Nat → Byte) (eq : ∀ i < 16, f i = g i) (l s : Nat) (n : Word) (j : Nat) (old : Byte) :
    HeaderWriter.wire l s n f j old = HeaderWriter.wire l s n g j old := by
  unfold HeaderWriter.wire; by_cases test : 6 ≤ j ∧ j < 22
  · simp only [if_pos test,eq (j-6) (by omega)]
  · simp only [if_neg test]

def headerRun (od sd out schema : Word) (packed : BitVec 128) (cap reg start n : Word) (m : Mem) : Mem :=
  fun j => if start = 40 then WrittenPlain.observed od sd out schema packed cap reg start n (out+j) (m j)
    else WrittenPadded.observed od sd out schema packed cap reg start n (out+j) (m j)

def headerDomain (od sd out schema : Word) (packed : BitVec 128) (cap reg start n : Word) :=
  if start = 40 then HeaderSlotPlain.domain od sd out schema packed cap reg start n
    else HeaderSlotPadded.domain od sd out schema packed cap reg start n

theorem linkedHeader (od sd out schema : Word) (packed : BitVec 128) (cap reg start n : Word) (pre tail ys : List Byte)
    (l : T_Layout) (outside : Mem) (header : 40 ≤ pre.length)
    (startABI : start.toNat = pre.length) (layoutABI : reg.toNat = HeaderWriter.tag l)
    (ysABI : ∀ i < 16, HeaderWriter.atSchema packed i = atByte ys i)
    (valid : headerDomain od sd out schema packed cap reg start n = true) :
    headerRun od sd out schema packed cap reg start n (view (pre++tail) outside) =
      view (HeaderWriter.output pre ys l pre.length n ++ tail) outside := by
  funext j
  let old := view (pre++tail) outside j
  have delta : out+j-out = j := by rw [BitVec.add_comm out j,BitVec.add_sub_cancel]
  have actual : headerRun od sd out schema packed cap reg start n (view (pre++tail) outside) j =
      HeaderWriter.coreByte reg.toNat start.toNat n (HeaderWriter.atSchema packed) j.toNat old := by
    by_cases plain : start = 40
    · simp only [headerDomain,if_pos plain] at valid
      simpa only [headerRun,if_pos plain,delta,old] using (WrittenPlain.joined od sd out schema packed cap reg start n (out+j) old valid).1
    · simp only [headerDomain,if_neg plain] at valid
      simpa only [headerRun,if_neg plain,delta,old] using (WrittenPadded.joined od sd out schema packed cap reg start n (out+j) old valid).1
  rw [actual,startABI,layoutABI]
  let written := HeaderWriter.output pre ys l pre.length n
  have wl : written.length = pre.length := by simp [written]
  by_cases leading : j.toNat < pre.length
  · have prior : old = atByte pre j.toNat := by simp [old,view,show j.toNat<pre.length+tail.length by omega,appendLeft _ _ _ leading]
    change _ = view (written++tail) outside j
    rw [HeaderWriter.source_effect _ _ _ _ _ _ header,prior,schemaWire _ _ ysABI]
    simp only [view,List.length_append,wl,if_pos (show j.toNat<pre.length+tail.length by omega),appendLeft _ _ _ (show j.toNat<written.length by omega)]
    exact (HeaderWriter.output_at pre ys l pre.length n j.toNat header leading).symm
  · rw [HeaderWriter.retainedChecksumAndSuffix _ _ _ _ _ _ header (Or.inr (by omega))]
    change view (pre++tail) outside j = view (written++tail) outside j
    simp only [view,List.length_append,wl,beyond pre written tail wl.symm j.toNat (by omega)]

def wordRun (cap check : Word) (m : Mem) : Mem :=
  fun j => (FrameWordRange.run cap 31 check j (m j)).2

theorem linkedWord (cap check : Word) (pre tail : List Byte) (outside : Mem) (header : 40 ≤ pre.length)
    (fit : pre.length ≤ cap.toNat) :
    wordRun cap check (view (pre++tail) outside) = view (FrameWordSource.output pre 31 check ++ tail) outside := by
  let post := FrameWordSource.output pre 31 check
  have pl : post.length = pre.length := by simp [post,FrameWordSource.output]
  funext j
  rw [wordRun,(FrameWordSource.linkedByte cap 31 j check _ (by change 31+8 ≤ cap.toNat; omega)).2]
  by_cases leading : j.toNat < pre.length
  · simp only [view,List.length_append,show (FrameWordSource.output pre 31 check).length = pre.length from pl,if_pos (show j.toNat<pre.length+tail.length by omega),
      appendLeft pre tail j.toNat leading,appendLeft (FrameWordSource.output pre 31 check) tail j.toNat (show j.toNat<post.length by omega),FrameWordSource.outputAt pre 31 check j.toNat leading]
    rfl
  · rw [FrameWordSource.effect,if_neg (by change ¬ (31 ≤ j.toNat ∧ j.toNat < 31+8); omega)]
    change view (pre++tail) outside j = view (post++tail) outside j
    simp only [view,List.length_append,pl,beyond pre post tail pl.symm j.toNat (by omega)]

/-- Each route encodes the linked ordered list emitted by the call-site decoder. -/
def execute (route : BitVec 2) (header : Mem → Mem) (word : Word → Mem → Mem) (helper : Mem → Word × Mem) (m : Mem) : Mem :=
  if route = 1 then word 0 (header m) else
  if route = 2 then let (check,after) := helper m; word check (header after) else
  if route = 3 then let (check,after) := helper (header m); word check after else m

end Norito.Release.FrameSuccess
