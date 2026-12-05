import PreparedFrame

namespace Norito.Release.PreparedCrcCall
open SpanHeap
structure Registers where
  x0 : W
  x1 : W
  x2 : W
  deriving DecidableEq

/-- Values sampled at the linked BL before the CRC call clobbers caller-saved registers. -/
def live (out align n layout : W) : Registers :=
REGISTER_PROJECTION

set_option linter.unusedVariables false in
/-- This projection records whether the physical CRC call occurred on each lifted path.
    Definitional equality ties that partition to the independently replayed route proof. -/
def callRoute (out schema src cap schemaLen srcLen n align layout : W) : BitVec 2 :=
ROUTE_PROJECTION

theorem sameRoute : callRoute = FrameSealActions.run := rfl

def captured (q : PreparedFrame.Request) (h : Heap) : Option Registers :=
  let r := PreparedFrame.args q h
  if callRoute r.out r.schema r.src r.cap r.sch r.sl r.n r.align 1 = 2 then
    some (live r.out r.align r.n 1) else none

private theorem liveWords (out a n : W) (ok : EncoderStart.cursor 1 a ≠ 0) :
    live out a n 1 = ⟨0,out+EncoderStart.cursor 1 a,n-EncoderStart.cursor 1 a⟩ := by
  unfold live EncoderStart.cursor StartOffset.offsetValue at *
  split at ok
  · contradiction
  next valid =>
    simp
    repeat' split
    all_goals first | rfl | contradiction | (exfalso; apply valid; assumption) | bv_omega

/-- The physical cursor, available capacity and exact CRC span at an admitted call. -/
theorem sizes (q : PreparedFrame.Request) (h : Heap) (yes : PreparedFrame.admitted q h) :
    let n := (PreparedFrame.payload q h).next
    let p := EncoderStart.cursor 1 q.alignment
    let d := PreparedFrame.sourceData q h
    n.toNat = p.toNat+d.length ∧ p.toNat+d.length ≤ q.cap.toNat ∧
    0 < d.length ∧ d.length ≤ 67108864 ∧ 40 ≤ p.toNat := by
  let size := (TextWriter.usedWord h q.src).toNat
  have small := yes.2.1
  have width := PreparedFrame.widthBound size small
  rw [PreparedFrame.compactWidth] at width
  have positive := SpanPrefix.groups_pos size
  have length := PreparedFrame.nextIsSize q h ⟨small,by simpa only [PreparedFrame.compactWidth] using yes.2.2⟩
  have floor := (EncoderStart.start .v_Compact 1 q.alignment rfl).2.2.2.2.1
  change ((EncoderStart.cursor 1 q.alignment).toNat:Int)=0 ∨ 40≤((EncoderStart.cursor 1 q.alignment).toNat:Int) at floor
  have nz : (EncoderStart.cursor 1 q.alignment).toNat≠0 := fun e => yes.1 (BitVec.eq_of_toNat_eq e)
  have fits := yes.2.2
  change (PreparedFrame.payload q h).next.toNat=(EncoderStart.cursor 1 q.alignment).toNat+SpanPrefix.groups size+size at length
  change (EncoderStart.cursor 1 q.alignment).toNat+SpanPrefix.groups size+size ≤ q.cap.toNat at fits
  change size≤65535 at small
  simp only [PreparedFrame.sourceData,List.length_ofFn]
  change _ = _+(SpanPrefix.groups size+size) ∧
    _+(SpanPrefix.groups size+size) ≤ _ ∧ 0<SpanPrefix.groups size+size ∧
    SpanPrefix.groups size+size≤67108864 ∧ 40≤(EncoderStart.cursor 1 q.alignment).toNat
  omega

/-- Every admitted prepared frame reaches this BL, including the empty Text, whose
    compact length prefix is one byte. The source pointer and size do not wrap. -/
theorem arguments (q : PreparedFrame.Request) (h : Heap)
    (mapped : q.dst.toNat + q.cap.toNat < 2^64)
    (schema : PreparedSeal.ready q.dst q.cap q.schema 16)
    (yes : PreparedFrame.admitted q h) :
    ∃ a, captured q h = some a ∧ a.x0 = 0 ∧
      a.x1.toNat = q.dst.toNat + (EncoderStart.cursor 1 q.alignment).toNat ∧
      a.x2.toNat = (PreparedFrame.sourceData q h).length := by
  let r := PreparedFrame.args q h
  let n := (PreparedFrame.payload q h).next
  let p := EncoderStart.cursor 1 q.alignment
  let d := PreparedFrame.sourceData q h
  obtain ⟨len,within,pos,limit,floor⟩ := sizes q h yes
  change n.toNat=p.toNat+d.length at len
  change p.toNat+d.length≤q.cap.toNat at within
  change 0<d.length at pos
  change d.length≤67108864 at limit
  change 40≤p.toNat at floor
  have pn : p≤n := by change p.toNat≤n.toNat; omega
  have rawLen : (n-p).toNat = d.length := by rw [BitVec.toNat_sub_of_le pn]; omega
  have accepted : SealWriterRefusal.sealOK 1 r.align r.cap r.sch r.sl r.n = true := by
    apply decide_eq_true
    change (16:W)=16 ∧ (40:W)≤p ∧ p≤n ∧ n≤q.cap ∧ n-p≤(67108864:W)
    refine ⟨rfl,floor,pn,?_,?_⟩
    · change n.toNat≤q.cap.toNat; omega
    · change (n-p).toNat≤67108864; omega
  have abi := PreparedSeal.readyLayout q.dst q.cap q.schema 16 1 schema
  have route := beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (FrameSealActions.route r.out r.schema r.src r.cap r.sch r.sl r.n r.align 1 abi)).2
  rw [accepted] at route
  change FrameSealActions.run _ _ _ _ _ _ _ _ _ = (if n-p=0 then 1 else 2) at route
  have nz : n-p≠0 := by intro eq; rw [eq] at rawLen; change 0=d.length at rawLen; omega
  rw [if_neg nz] at route
  let a := live q.dst q.alignment n 1
  refine ⟨a,?_,?_⟩
  · change (if callRoute r.out r.schema r.src r.cap r.sch r.sl r.n r.align 1=2 then some a else none) = _
    rw [sameRoute,if_pos route]
  · have liveEq : a = ⟨0,q.dst+p,n-p⟩ := liveWords _ _ _ yes.1
    rw [liveEq]
    exact ⟨rfl,BitVec.toNat_add_of_lt (by omega),rawLen⟩

/-- On the caller's actual memory at the BL, reading X2 bytes from X1 yields the
    length prefix and original Text bytes. This theorem uses no CRC result premise. -/
theorem input (q : PreparedFrame.Request) (h : Heap)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (schema : PreparedSeal.ready q.dst q.cap q.schema 16)
    (yes : PreparedFrame.admitted q h)
    (physical : FrameSuccess.Heap) (visible : W → Bool) (unseen : FrameSuccess.Mem)
    (entered : FrameSuccess.observe q.dst visible unseen physical =
      PreparedFrame.relative (PreparedSeal.address (PreparedFrame.payload q h).after) q.dst)
    (loan : ∀ j : W, j.toNat < q.cap.toNat → visible j = true) :
    ∃ a, captured q h = some a ∧ a.x0 = 0 ∧
      CrcCopyResult.bytes physical a.x1.toNat a.x2.toNat = PreparedFrame.sourceData q h := by
  obtain ⟨a,site,mode,ptr,cnt⟩ := arguments q h mapped.1 schema yes
  let p := (EncoderStart.cursor 1 q.alignment).toNat
  let n := (PreparedFrame.payload q h).next.toNat
  let xs := PreparedFrame.payloadBytes q h
  let pre := xs.take p
  let d := PreparedFrame.dataBytes q h
  let tail := (xs.drop p).drop (n-p)
  have source := PreparedFrame.crcInput q h mapped separate yes
  change d=PreparedFrame.sourceData q h at source
  change a.x1.toNat = q.dst.toNat + p at ptr
  rw [←source] at cnt
  obtain ⟨within,cap,_,_,_⟩ := sizes q h yes
  rw [←source] at within cap
  change n=p+d.length at within
  change p+d.length≤q.cap.toNat at cap
  have xlen : xs.length = q.cap.toNat := by simp [xs,PreparedFrame.payloadBytes,PreparedFrame.bytes]
  obtain ⟨split,beg,total⟩ := PreparedFrame.prefixParts xs p n (by omega)
  change pre++d++tail=xs at split
  change pre.length=p at beg
  have shownHeap : FrameSuccess.observe q.dst visible unseen physical =
      FrameSuccess.view (pre++d++tail) (PreparedFrame.relative (PreparedSeal.address (PreparedFrame.payload q h).after) q.dst) := by
    rw [split]; exact entered.trans (PreparedFrame.sameMemory ..).symm
  refine ⟨a,site,mode,?_⟩
  rw [←source,cnt,ptr,Int.natCast_add,←beg,FrameSuccess.nativeInput]
  apply FrameSuccess.sourceBytes
  apply FrameSuccess.sealInput q.dst pre d tail _ unseen visible physical (by omega) shownHeap
  intro j _ hi; apply loan; omega

open Lean in
run_cmd do
  let allowed ← collectAxioms ``PreparedFrame.outcome
  for th in [``arguments,``input] do
    for ax in ← collectAxioms th do
      unless allowed.contains ax do throwError "unexpected CRC handoff axiom {ax}"

#print axioms input
end Norito.Release.PreparedCrcCall
