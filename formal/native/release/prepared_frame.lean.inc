import PreparedSeal
import FrameSuccessCrc

namespace Norito.Release.PreparedFrame
open SpanHeap HeaderContract MakotoPkg.m_payload
open FrameSuccess (Args)

abbrev Mem := EncoderSealResult.Heap

/-- The caller addresses its output by pointer. The frame writer observes offsets from that pointer. -/
def relative (h : Mem) (dst : W) : Mem := fun j => h (dst+j)

def bytes (h : Mem) (dst cap : W) := List.ofFn fun i : Fin cap.toNat => h (dst+BitVec.ofNat 64 i.val)

theorem sameMemory (h : Mem) (dst cap : W) :
    FrameSuccess.view (bytes h dst cap) (relative h dst) = relative h dst := by
  funext j
  by_cases inside : j.toNat < cap.toNat
  · simp [FrameSuccess.view,bytes,relative,HeaderContract.atByte,List.getD_eq_getElem?_getD,inside]
  · simp [FrameSuccess.view,bytes,inside]

theorem prefixParts (xs : List (BitVec 8)) (p n : Nat) (valid : p≤n ∧ n≤xs.length) :
    let pre := xs.take p
    let d := (xs.drop p).take (n-p)
    let tail := (xs.drop p).drop (n-p)
    pre++d++tail=xs ∧ pre.length=p ∧ pre.length+d.length=n := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · simp [List.length_take];omega
  · simp [List.length_take,List.length_drop];omega

def frameHeap (r : Args) (l : T_Layout) (helper : Mem → W × Mem) (h : Mem) : Mem :=
  fun p => FrameSuccess.sealRun r l helper (relative h r.out) (p-r.out)

/-- Use the normally returning hardware CRC execution on the payload situated in the
    actual buffer forwarded by the public encoder. No post-write bytes are supplied. -/
theorem forwarded (r : Args) (l : T_Layout) (h : Mem) (helper : Mem → W × Mem)
    (valid : SealWriterRefusal.valid r.out r.schema r.cap r.sch (FrameSuccess.reg l)=true)
    (admitted : SealWriterRefusal.sealOK (FrameSuccess.reg l) r.align r.cap r.sch r.sl r.n=true)
    (schema : ∀ i<16, HeaderWriter.atSchema r.packed i = atByte (bytes h r.schema r.sch) i)
    (crc : let xs := bytes h r.out r.cap
      let p := (FrameSuccess.start r l).toNat
      let d := (xs.drop p).take (r.n.toNat-p)
      d≠[] → ∃ call : FrameSuccess.Call r.out r.cap (relative h r.out) helper,
        let src := (r.out.toNat : Int)+p
        (src+d.length≤call.stack ∨ call.stack+call.stackSize≤src) ∧
        CrcCopyResult.Run call.orig src none d.length call.stack call.stackSize call.result call.final) :
    let p := (FrameSuccess.start r l).toNat
    let xs := bytes h r.out r.cap
    let pre := xs.take p
    let d := (xs.drop p).take (r.n.toNat-p)
    let tail := (xs.drop p).drop (r.n.toNat-p)
    let wire := FrameSuccess.completed pre d tail (bytes h r.schema r.sch) l (r.n-FrameSuccess.start r l)
    let reply := EncoderSealResult.callee r.out r.cap r.sch r.n r.align (FrameSuccess.reg l) h (frameHeap r l helper)
    reply.present=1 ∧ reply.size=r.n ∧
    (∀ j, reply.heap (r.out+j) = FrameSuccess.view wire (relative h r.out) j) ∧
    (∀ q, r.cap.toNat≤(q-r.out).toNat → reply.heap q=h q) := by
  let xs := bytes h r.out r.cap
  let p := (FrameSuccess.start r l).toNat
  let pre := xs.take p
  let d := (xs.drop p).take (r.n.toNat-p)
  let tail := (xs.drop p).drop (r.n.toNat-p)
  let ys := bytes h r.schema r.sch
  let old := relative h r.out
  have bound : p≤r.n.toNat ∧ r.n.toNat≤r.cap.toNat := by
    have rule := admitted
    simp only [SealWriterRefusal.sealOK,decide_eq_true_eq] at rule
    exact ⟨rule.2.2.1,rule.2.2.2.1⟩
  have capLen : xs.length=r.cap.toNat := by simp [xs,bytes]
  have split := prefixParts xs p r.n.toNat (by omega)
  change pre++d++tail=xs ∧ pre.length=p ∧ pre.length+d.length=r.n.toNat at split
  have mem : FrameSuccess.view (pre++d++tail) old = old := by rw [split.1]; exact sameMemory ..
  have pos : d≠[] → ∃ call : FrameSuccess.Call r.out r.cap (FrameSuccess.view (pre++d++tail) old) helper,
        let src := (r.out.toNat : Int)+pre.length
        (src+d.length≤call.stack ∨ call.stack+call.stackSize≤src) ∧
        CrcCopyResult.Run call.orig src none d.length call.stack call.stackSize call.result call.final := by
    rw [mem,split.2.1]; exact crc
  have phys := FrameSuccess.sealNative r l pre d tail ys old helper valid admitted split.2.1.symm split.2.2.symm
    (by simp [ys,bytes]) schema (by rw [split.1,capLen]) pos
  rw [mem] at phys
  obtain ⟨wire,tag,_⟩ := phys
  have words := SealWriterRefusal.outcome (FrameSuccess.reg l) r.align r.cap r.out r.schema r.src r.sch r.sl r.n valid
  simp only [Bool.and_eq_true,beq_iff_eq,admitted,if_true] at words
  obtain ⟨⟨⟨_,_⟩,called⟩,ret⟩ := words
  dsimp only [EncoderSealResult.callee]
  simp only [called,eq_self,if_true]
  refine ⟨tag,ret,?_,?_⟩
  · intro j; unfold frameHeap; rw [wire]
    rw [show r.out+j-r.out=j by bv_omega]
  · intro q far
    unfold frameHeap; rw [wire]
    have length : (FrameSuccess.completed pre d tail ys l (r.n-FrameSuccess.start r l)).length = r.cap.toNat := by
      simp [FrameSuccess.completed,FrameWordSource.output,HeaderWriter.output]
      have total := congrArg List.length split.1
      simp [capLen] at total; omega
    change FrameSuccess.view (FrameSuccess.completed pre d tail ys l _) old (q-r.out)=h q
    rw [FrameSuccess.view,length,if_neg (Nat.not_lt.mpr far)]
    change h (r.out+(q-r.out))=h q
    congr 1
    bv_omega

def pack (b : Nat → BitVec 8) : BitVec 128 :=
  b 15 ++ b 14 ++ b 13 ++ b 12 ++ b 11 ++ b 10 ++ b 9 ++ b 8 ++ b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0

theorem packByte (b : Nat → BitVec 8) (i : Nat) (bound : i<16) :
    HeaderWriter.atSchema (pack b) i = b i := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold pack HeaderWriter.atSchema
  all_goals bv_decide

def readSchema (h : Mem) (base : W) := pack fun i => h (base+BitVec.ofNat 64 i)

theorem schemaRead (h : Mem) (base : W) (i : Nat) (bound : i<16) :
    HeaderWriter.atSchema (readSchema h base) i = atByte (bytes h base 16) i := by
  unfold readSchema
  rw [packByte _ _ bound]
  have read (cap : W) (inside : i<cap.toNat) :
      atByte (bytes h base cap) i = h (base+BitVec.ofNat 64 i) := by
    simp [bytes,atByte,List.getD_eq_getElem?_getD,inside]
  exact (read 16 bound).symm

structure Request where
  dst : W
  cap : W
  src : W
  alignment : W
  schema : W
  outDescriptor : W
  schemaDescriptor : W

def payload (q : Request) (h : Heap) :=
  TextWriter.machine h q.dst q.cap (EncoderStart.cursor 1 q.alignment) q.src (TextWriter.usedWord h q.src) .v_Compact

def args (q : Request) (h : Heap) : Args :=
  ⟨q.outDescriptor,q.schemaDescriptor,q.dst,q.schema,0,q.cap,16,0,(payload q h).next,q.alignment,readSchema (PreparedSeal.address (payload q h).after) q.schema⟩

def payloadBytes (q : Request) (h : Heap) := bytes (PreparedSeal.address (payload q h).after) q.dst q.cap

def dataBytes (q : Request) (h : Heap) :=
  let p := (EncoderStart.cursor 1 q.alignment).toNat
  ((payloadBytes q h).drop p).take ((payload q h).next.toNat-p)

def completeBytes (q : Request) (h : Heap) :=
  let p := EncoderStart.cursor 1 q.alignment
  let n := (payload q h).next
  let xs := payloadBytes q h
  FrameSuccess.completed (xs.take p.toNat) (dataBytes q h) ((xs.drop p.toNat).drop (n.toNat-p.toNat))
    (bytes (PreparedSeal.address (payload q h).after) q.schema 16) .v_Compact (n-p)

def traced (q : Request) (h : Heap) (helper : Mem → W × Mem) : Prop :=
  let d := dataBytes q h
  let p := (EncoderStart.cursor 1 q.alignment).toNat
  let m := PreparedSeal.address (payload q h).after
  d≠[] → ∃ call : FrameSuccess.Call q.dst q.cap (relative m q.dst) helper,
    let src := (q.dst.toNat:Int)+p
    (src+d.length≤call.stack ∨ call.stack+call.stackSize≤src) ∧
    CrcCopyResult.Run call.orig src none d.length call.stack call.stackSize call.result call.final

/-- Compact lengths have one to three base-128 digits over the owned Text domain. -/
theorem compactWidth (size : Nat) :
    TextRows.modeWidth 1 size = SpanPrefix.groups size := by
  rw [TextRows.sameWidth, SpanRows.width]
  rfl

theorem widthBound (size : Nat) (small : size ≤ 65535) : TextRows.modeWidth 1 size ≤ 3 := by
  rw [compactWidth]
  by_cases one : size < 128
  · rw [SpanPrefix.groups_range size 1 (by decide) (Or.inl rfl) one]; decide
  by_cases two : size < 16384
  · rw [SpanPrefix.groups_range size 2 (by decide) (Or.inr (by omega)) two]; decide
  rw [SpanPrefix.groups_range size 3 (by decide) (Or.inr (by omega)) (by omega)]; decide

def frameSize (q : Request) (h : Heap) : Nat :=
  let size := (TextWriter.usedWord h q.src).toNat
  (EncoderStart.cursor 1 q.alignment).toNat + SpanPrefix.groups size + size

/-- Admission depends only on the input registers and the stored length. Use natural
    addition so a sum beyond the word range cannot pass by wrapping. -/
def admitted (q : Request) (h : Heap) : Prop :=
  EncoderStart.cursor 1 q.alignment ≠ 0 ∧ (TextWriter.usedWord h q.src).toNat ≤ 65535 ∧
    frameSize q h ≤ q.cap.toNat

theorem admittedSource (q : Request) (h : Heap) :
    admitted q h ↔
      let start := MakotoPkg.m_frame.sf_offset .v_Compact q.alignment.toNat
      let len : Int := (TextWriter.usedWord h q.src).toNat
      start ≠ 0 ∧ len ≤ 65535 ∧ start + sf_groups len + len ≤ (q.cap.toNat : Int) := by
  let p := EncoderStart.cursor 1 q.alignment
  have pos : MakotoPkg.m_frame.sf_offset .v_Compact q.alignment.toNat = (p.toNat : Int) :=
    StartOffset.offsetSource .v_Compact q.alignment
  have zero : p=0 ↔ p.toNat=0 := ⟨fun e => by rw [e]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  unfold admitted frameSize
  dsimp only
  rw [pos,SpanPrefix.groups_source]
  change (p≠0 ∧ _ ∧ _) ↔ _
  have nonzero : p≠0 ↔ p.toNat≠0 := not_congr zero
  rw [nonzero]; change (_ ∧ _ ∧ p.toNat + _ + _ ≤ _) ↔ _
  omega

instance (q : Request) (h : Heap) : Decidable (admitted q h) := by unfold admitted; infer_instance

theorem nextIsSize (q : Request) (h : Heap)
    (fits : let size := (TextWriter.usedWord h q.src).toNat
      size≤65535 ∧ (EncoderStart.cursor 1 q.alignment).toNat+TextRows.modeWidth 1 size+size≤q.cap.toNat) :
    (payload q h).next.toNat = frameSize q h := by
  let size := TextWriter.usedWord h q.src
  let p := EncoderStart.cursor 1 q.alignment
  let w := TextRows.modeWidth 1 size.toNat
  have widthSmall : w ≤ 3 := widthBound _ fits.1
  have wordWidth : (BitVec.ofNat 64 w).toNat=w := Nat.mod_eq_of_lt (by omega)
  have accepts := (TextWriter.admit p q.cap size (BitVec.ofNat 64 w)).mpr (by rw [wordWidth]; exact fits)
  change (TextWriter.machine h q.dst q.cap p q.src size .v_Compact).next.toNat = _
  unfold TextWriter.machine
  dsimp only
  change ((if TextWriter.accepts p q.cap size (BitVec.ofNat 64 w) then _ else _) : SpanWriter.Reply).next.toNat = _
  rw [if_pos accepts]
  change (BitVec.ofNat 64 (p.toNat+w+size.toNat)).toNat = _
  have upper : p.toNat+w+size.toNat ≤ q.cap.toNat := fits.2
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt upper q.cap.isLt)]
  change p.toNat + TextRows.modeWidth 1 size.toNat + size.toNat = p.toNat + SpanPrefix.groups size.toNat + size.toNat
  rw [compactWidth]

/-- The checksum input as a function of the original object, independent of the output buffer. -/
def sourceData (q : Request) (h : Heap) : List (BitVec 8) :=
  let n := (TextWriter.usedWord h q.src).toNat
  let w := SpanPrefix.groups n
  List.ofFn fun i : Fin (w+n) =>
    if i.val < w then BitVec.ofNat 8 (SpanPrefix.digit true n i.val)
    else h (q.src.toNat + (i.val-w))

theorem crcInput (q : Request) (h : Heap)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (yes : admitted q h) : dataBytes q h = sourceData q h := by
  let p := (EncoderStart.cursor 1 q.alignment).toNat
  let n := (TextWriter.usedWord h q.src).toNat
  let w := TextRows.modeWidth 1 n
  have small : n ≤ 65535 := yes.2.1
  have sameWidth : w = SpanPrefix.groups n := compactWidth n
  have fit : p+w+n ≤ q.cap.toNat := by simpa only [frameSize,←compactWidth] using yes.2.2
  have length : (payload q h).next.toNat = p+w+n := by
    simpa only [frameSize,←compactWidth] using nextIsSize q h ⟨small,fit⟩
  have digits := (TextRows.admitted 1 n p q.cap.toNat q.dst.toNat q.src.toNat (by omega)
    fit ⟨mapped.1,by omega⟩ (by omega)).2
  have same : (payload q h).after = write h (q.dst.toNat+p) q.src.toNat w n (TextRows.nativeByte 1 n) := by
    have widthSmall := widthBound n small
    have repr : (BitVec.ofNat 64 w).toNat=w := Nat.mod_eq_of_lt (by change w≤3 at widthSmall; omega)
    have ok := (TextWriter.admit (EncoderStart.cursor 1 q.alignment) q.cap (TextWriter.usedWord h q.src)
      (BitVec.ofNat 64 w)).mpr (by rw [repr]; exact ⟨small,fit⟩)
    unfold payload TextWriter.machine
    dsimp only
    change ((if TextWriter.accepts _ _ _ (BitVec.ofNat 64 w) then _ else _) : SpanWriter.Reply).after=_
    rw [if_pos ok]; rfl
  have diff : (payload q h).next.toNat - p = w+n := by omega
  unfold dataBytes
  change ((payloadBytes q h).drop p).take ((payload q h).next.toNat-p)=_
  rw [diff]
  have cap : (payloadBytes q h).length = q.cap.toNat := by simp [payloadBytes,bytes]
  have len : (((payloadBytes q h).drop p).take (w+n)).length = w+n := by
    simp [List.length_take,List.length_drop,cap]; omega
  apply List.ext_getElem
  · rw [len]; simp [sourceData,n,sameWidth]
  · intro i inside rhs
    have lt : i < w+n := by rwa [len] at inside
    have safe : q.dst.toNat + (p+i) < 2^64 := by omega
    have jword : p+i < 2^64 := by omega
    rw [List.getElem_take,List.getElem_drop]
    simp only [payloadBytes,bytes,List.getElem_ofFn,PreparedSeal.address,sourceData]
    change (payload q h).after (q.dst+BitVec.ofNat 64 (p+i)).toNat =
      if i < SpanPrefix.groups n then _ else _
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt jword,Nat.mod_eq_of_lt safe,same,←sameWidth]
    by_cases head : i<w
    · rw [if_pos head,←Nat.add_assoc,headByte head,digits i head]
      have rank : i<SpanRows.machineWidth true n := by rw [SpanRows.width]; change i<SpanPrefix.groups n; rwa [←sameWidth]
      have byte := SpanRows.exactByte true n i (TextWriter.usedWord h q.src).isLt rank
      rw [←byte]; simp
    · rw [if_neg head]
      have split : q.dst.toNat+(p+i) = q.dst.toNat+p+w+(i-w) := by omega
      rw [split,copyByte (by omega) (by omega)]

/-- The expected frame is determined by the initial caller heap and its arguments. -/
def sourceWire (q : Request) (h : Heap) :=
  let p := (EncoderStart.cursor 1 q.alignment).toNat
  let xs := bytes (PreparedSeal.address h) q.dst q.cap
  FrameSuccess.completed (xs.take p) (sourceData q h) (xs.drop (frameSize q h))
    (bytes (PreparedSeal.address h) q.schema 16) .v_Compact (BitVec.ofNat 64 (frameSize q h-p))

theorem wireFromInput (q : Request) (h : Heap)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (schemaLoan : PreparedSeal.ready q.dst q.cap q.schema 16)
    (yes : admitted q h) : completeBytes q h = sourceWire q h := by
  let r := payload q h
  let p := EncoderStart.cursor 1 q.alignment
  let n := frameSize q h
  have fit : (TextWriter.usedWord h q.src).toNat≤65535 ∧ p.toNat+TextRows.modeWidth 1 (TextWriter.usedWord h q.src).toNat+
       (TextWriter.usedWord h q.src).toNat ≤ q.cap.toNat :=
    ⟨yes.2.1,by simpa only [frameSize,←compactWidth] using yes.2.2⟩
  have len : r.next.toNat = n := nextIsSize q h fit
  have le : p.toNat≤n := by unfold n frameSize; dsimp only; change p.toNat≤p.toNat+_+_; omega
  have bound : n≤q.cap.toNat := yes.2.2
  have leftAlone := (TextWriter.verified h q.dst q.cap p q.src .v_Compact mapped separate).2.2.2.2
  have same (base : W) (i : Nat) (nowrap : base.toNat+i<2^64)
      (outside : base.toNat+i<q.dst.toNat+p.toNat ∨ q.dst.toNat+n≤base.toNat+i) :
      PreparedSeal.address r.after (base+BitVec.ofNat 64 i) = PreparedSeal.address h (base+BitVec.ofNat 64 i) := by
    simp only [PreparedSeal.address,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i<2^64 by omega),
      Nat.mod_eq_of_lt nowrap]
    apply leftAlone; change _ ∨ q.dst.toNat + r.next.toNat ≤ _; rwa [len]
  let xs := bytes (PreparedSeal.address h) q.dst q.cap
  have pre : (payloadBytes q h).take p.toNat=xs.take p.toNat := by
    apply List.ext_getElem
    · simp [payloadBytes,bytes,xs]
    · intro i a b
      have hi : i<p.toNat ∧ i<q.cap.toNat := by simp [xs,bytes,List.length_take] at b; omega
      simp only [xs,payloadBytes,bytes,List.getElem_take,List.getElem_ofFn]
      exact same _ i (by omega) (Or.inl (by omega))
  have post : (payloadBytes q h).drop n=xs.drop n := by
    apply List.ext_getElem
    · simp [payloadBytes,bytes,xs]
    · intro i a b
      have hi : i<q.cap.toNat-n := by simpa [xs,bytes] using b
      simp only [xs,payloadBytes,bytes,List.getElem_drop,List.getElem_ofFn]
      exact same _ (n+i) (by omega) (Or.inr (by omega))
  have schema : bytes (PreparedSeal.address r.after) q.schema 16 = bytes (PreparedSeal.address h) q.schema 16 := by
    have ready := schemaLoan
    simp only [PreparedSeal.ready,SealWriterRefusal.valid,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,beq_iff_eq] at ready
    have schemaBound : q.schema.toNat+16<2^64 :=
      by have hb := ready.1.1.2; change q.schema.toNat ≤ 18446744073709551599 at hb; omega
    have disj : q.cap=0 ∨ q.dst.toNat+q.cap.toNat ≤ q.schema.toNat ∨ q.schema.toNat+16 ≤ q.dst.toNat := by
      rcases ready.2 with (z|z)|left|right
      · exact Or.inl z
      · contradiction
      · right; left; change (q.dst+q.cap).toNat≤_ at left; rwa [BitVec.toNat_add_of_lt mapped.1] at left
      · right; right; change (q.schema+16).toNat≤_ at right; rwa [BitVec.toNat_add_of_lt schemaBound] at right
    apply List.ext_getElem
    · simp [bytes]
    · intro i a b
      have hi : i<16 := by simpa [bytes] using b
      simp only [bytes,List.getElem_ofFn]
      apply same _ i (by omega)
      rcases disj with z|lo|up
      · rw [z] at bound; change n≤0 at bound; omega
      · right; omega
      · left; omega
  have diff : r.next-p=BitVec.ofNat 64 (n-p.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have ple : p≤r.next := by change p.toNat≤r.next.toNat; omega
    rw [BitVec.toNat_sub_of_le ple,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := q.cap.isLt; omega)]
  unfold completeBytes sourceWire
  dsimp only
  change FrameSuccess.completed _ _ (((payloadBytes q h).drop p.toNat).drop (r.next.toNat-p.toNat))
    (bytes (PreparedSeal.address r.after) q.schema 16) .v_Compact (r.next-p) = _
  rw [List.drop_drop,len,show p.toNat+(n-p.toNat)=n by omega,post,crcInput q h mapped separate yes,schema,diff,pre]

theorem wireLength (q : Request) (h : Heap) (yes : admitted q h) :
    (sourceWire q h).length=q.cap.toNat := by
  have fit := yes.2.2
  simp [frameSize] at fit
  simp [sourceWire,FrameSuccess.completed,HeaderWriter.output,FrameWordSource.output,
    bytes,sourceData,frameSize,List.length_take]
  omega

/-- The public writer uses the owned bytes, commits the compact layout marker, passes its
    actual next cursor to seal and returns the complete checksummed frame on the same loan. -/
theorem compact (q : Request) (h : Heap) (helper : Mem → W × Mem)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (schemaLoan : PreparedSeal.ready q.dst q.cap q.schema 16)
    (aligned : EncoderStart.cursor 1 q.alignment≠0)
    (fits : let size := (TextWriter.usedWord h q.src).toNat
      size≤65535 ∧ (EncoderStart.cursor 1 q.alignment).toNat+TextRows.modeWidth 1 size+size≤q.cap.toNat)
    (crc : traced q h helper) :
    let first := EncoderStart.initialized .v_Compact 1 q.alignment
    let p := EncoderStart.cursor 1 q.alignment
    let r := payload q h
    let bits := EncoderText.row first r.ok
    let state := EncoderText.writer first bits r.next.toNat
    StartBits.native 1 q.alignment=(true,EncoderStart.record first) ∧
    EncoderStart.signed .v_Compact q.alignment.toNat first ∧
    EncoderText.signed first state (view h q.dst q.cap) (view r.after q.dst q.cap) ∧
    TextWriter.signedPost (view h q.dst q.cap) (view r.after q.dst q.cap) p.toNat r.next.toNat
      .v_Compact (TextWriter.value h q.src) true ∧
    ∃ e, SealDispatch.execute SealDispatch.raw ⟨EncoderSealResult.tag state.f_layout,state.f_failed,state.f_compact_length,
           EncoderSealResult.noField 18446744073709551615⟩ 30 SealDispatch.base {}=some e ∧
       let result := EncoderSealResult.finish q.dst q.cap 16 r.next q.alignment (PreparedSeal.address r.after)
         (frameHeap (args q h) .v_Compact helper) e
       result.present=1 ∧ result.size=r.next ∧
       PreparedSeal.sourceReturn (PreparedSeal.sealOption result.present result.size)=r.next ∧
       (∀ j, result.heap (q.dst+j)=FrameSuccess.view (completeBytes q h) (relative (PreparedSeal.address r.after) q.dst) j) ∧
       (∀ addr, q.cap.toNat≤(addr-q.dst).toNat → result.heap addr=PreparedSeal.address h addr) := by
  let r := payload q h
  let p := EncoderStart.cursor 1 q.alignment
  let initial := EncoderStart.initialized .v_Compact 1 q.alignment
  let size := TextWriter.usedWord h q.src
  let w := TextRows.modeWidth 1 size.toNat
  have ok : r.ok=true := (TextWriter.verified h q.dst q.cap p q.src .v_Compact mapped separate).2.1.mpr fits
  have took : EncoderText.row initial r.ok=13 := by
    rw [ok]
    change EncoderText.row ⟨.v_Compact,q.alignment.toNat,p.toNat,decide (p=0),false,18446744073709551615⟩ true=13
    rw [show decide (p=0)=false from decide_eq_false aligned]
    rfl
  have finishPos : r.next.toNat=p.toNat+w+size.toNat :=
    by simpa only [frameSize,←compactWidth] using nextIsSize q h fits
  obtain ⟨first,start,wrote,_,write⟩ := PreparedStart.writeText h q.dst q.cap q.src q.alignment mapped separate
  obtain ⟨after,text⟩ := write aligned
  rw [after] at wrote text
  change TextWriter.signedPost _ _ _ _ _ _ r.ok at text
  rw [ok] at text
  refine ⟨first,start,wrote,text,?_⟩
  let f := args q h
  have floor : 40≤p.toNat := by
    have pair := start.2.2.2.1
    change (p.toNat:Int)=0 ∨ 40≤(p.toNat:Int) at pair
    have nz : p.toNat≠0 := by
      intro z; apply aligned; exact BitVec.eq_of_toNat_eq z
    omega
  have accepted : SealWriterRefusal.sealOK (FrameSuccess.reg .v_Compact) f.align f.cap f.sch f.sl f.n=true := by
    apply decide_eq_true
    change (16:W)=16 ∧ (40:W)≤p ∧ p≤r.next ∧ r.next≤q.cap ∧ (r.next-p)≤67108864
    have upper : p.toNat+w+size.toNat≤q.cap.toNat := fits.2
    have le : p≤r.next := by change p.toNat≤r.next.toNat; omega
    refine ⟨rfl,floor,le,?_,?_⟩
    · change r.next.toNat≤q.cap.toNat; omega
    · change (r.next-p).toNat≤67108864
      have narrow : w≤3 := widthBound _ fits.1
      have small : size.toNat≤65535 := fits.1
      rw [BitVec.toNat_sub_of_le le]; omega
  have final := forwarded f .v_Compact (PreparedSeal.address r.after) helper
    (PreparedSeal.readyLayout _ _ _ _ 1 schemaLoan) accepted (schemaRead _ _) crc
  refine ⟨.forwarded 1,?_,final.1,final.2.1,?_,final.2.2.1,?_⟩
  · rw [SealDispatch.shape]
    change (some (if (EncoderText.writer initial (EncoderText.row initial r.ok) r.next.toNat).f_failed ||
      !EncoderSealResult.noField 18446744073709551615 then .refused else .forwarded
      (SealDispatch.effective 1 (EncoderText.writer initial (EncoderText.row initial r.ok) r.next.toNat).f_compact_length).val)
        : Option SealDispatch.Exit) = some (.forwarded 1)
    rw [took]; rfl
  · apply PreparedSeal.matchResult _ _ _ true
    exact Prod.ext final.1 final.2.1
  · intro addr far
    refine (final.2.2.2 addr far).trans ?_
    change r.after addr.toNat=h addr.toNat
    have same := (TextWriter.verified h q.dst q.cap p q.src .v_Compact mapped separate).2.2.2.2 addr.toNat
    apply same
    by_cases below : addr<q.dst
    · left; change addr.toNat<q.dst.toNat at below; omega
    · have le : q.dst≤addr := by bv_omega
      rw [BitVec.toNat_sub_of_le le] at far
      have upper : p.toNat+w+size.toNat≤q.cap.toNat := fits.2
      right; change q.dst.toNat+r.next.toNat≤addr.toNat
      change q.dst.toNat≤addr.toNat at le; omega

/-- Observe the return registers, public Core scalar and complete caller memory at the
    same dispatcher exit. Failure takes no CRC call and keeps the original heap. -/
theorem outcome (q : Request) (h : Heap) (helper : Mem → W × Mem)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat)
    (schemaLoan : PreparedSeal.ready q.dst q.cap q.schema 16)
    (crc : admitted q h → traced q h helper) :
    let first := EncoderStart.initialized .v_Compact 1 q.alignment
    let p := EncoderStart.cursor 1 q.alignment
    let r := payload q h
    let bits := EncoderText.row first r.ok
    let state := EncoderText.writer first bits r.next.toNat
    let after := if EncoderText.called bits then r.after else h
    let n := PreparedSeal.nextCursor bits p r.next
    let expected := BitVec.ofNat 64 (frameSize q h)
    ∃ e, SealDispatch.execute SealDispatch.raw ⟨EncoderSealResult.tag state.f_layout,state.f_failed,
          state.f_compact_length,EncoderSealResult.noField 18446744073709551615⟩ 30 SealDispatch.base {}=some e ∧
      let result := EncoderSealResult.finish q.dst q.cap 16 n q.alignment (PreparedSeal.address after)
        (frameHeap (args q h) .v_Compact helper) e
      (result.present,result.size) = (if admitted q h then (1,expected) else (0,0)) ∧
      PreparedSeal.sourceReturn (PreparedSeal.sealOption result.present result.size) =
        (if admitted q h then expected else 0) ∧
      (if admitted q h then
         (∀ j, result.heap (q.dst+j) = FrameSuccess.view (sourceWire q h) (relative (PreparedSeal.address h) q.dst) j) ∧
         (∀ addr, q.cap.toNat≤(addr-q.dst).toNat → result.heap addr=PreparedSeal.address h addr)
       else result.heap=PreparedSeal.address h) := by
  let first := EncoderStart.initialized .v_Compact 1 q.alignment
  let p := EncoderStart.cursor 1 q.alignment
  let r := payload q h
  let bits := EncoderText.row first r.ok
  let fx := frameHeap (args q h) .v_Compact helper
  by_cases yes : admitted q h
  · obtain ⟨aligned,small,fit⟩ := And.intro yes.1 yes.2
    have fits : (TextWriter.usedWord h q.src).toNat≤65535 ∧
        p.toNat+TextRows.modeWidth 1 (TextWriter.usedWord h q.src).toNat+(TextWriter.usedWord h q.src).toNat≤q.cap.toNat :=
      ⟨small,by simpa only [compactWidth] using fit⟩
    have ok : r.ok=true := (TextWriter.verified h q.dst q.cap p q.src .v_Compact mapped separate).2.1.mpr fits
    have took : bits=13 := by
      dsimp only [bits]
      rw [ok]
      change EncoderText.row ⟨.v_Compact,q.alignment.toNat,p.toNat,decide (p=0),false,18446744073709551615⟩ true=13
      rw [show decide (p=0)=false from decide_eq_false aligned]; rfl
    obtain ⟨_,_,_,_,e,run,tag,size,scalar,memory,unchanged⟩ :=
      compact q h helper mapped separate schemaLoan aligned fits (crc ⟨aligned,small,fit⟩)
    refine ⟨e,run,?_⟩
    have returned : BitVec.ofNat 64 (frameSize q h)=r.next := by rw [←nextIsSize q h fits]; exact BitVec.ofNat_toNat 64 r.next |>.trans (BitVec.setWidth_eq r.next)
    have called : EncoderText.called bits=true := by rw [took]; rfl
    have advance : PreparedSeal.nextCursor bits p r.next=r.next := by rw [took]; rfl
    dsimp only
    dsimp only [bits,first,r,p] at called advance
    simp only [called,if_true,advance,if_pos yes,returned]
    refine ⟨Prod.ext tag size,scalar,?_,unchanged⟩
    intro j
    by_cases within : j.toNat<q.cap.toNat
    · rw [memory,wireFromInput q h mapped separate schemaLoan yes]
      simp only [FrameSuccess.view,wireLength q h yes,if_pos within]
    · have far : q.cap.toNat≤(q.dst+j-q.dst).toNat := by rw [show q.dst+j-q.dst=j by bv_omega]; omega
      rw [unchanged _ far,FrameSuccess.view,wireLength q h yes,if_neg within]; rfl
  · have bad : p=0 ∨ r.ok=false := by
      by_cases z : p=0
      · exact Or.inl z
      right
      apply Bool.eq_false_iff.mpr
      intro ok
      have ⟨small,fit⟩ := (TextWriter.verified h q.dst q.cap p q.src .v_Compact mapped separate).2.1.mp ok
      exact yes ⟨z,small,by simpa only [frameSize,←compactWidth] using fit⟩
    obtain ⟨_,_,_,_,reject,_,e,run,shape,same⟩ :=
      PreparedSeal.encode h q.dst q.cap q.src q.alignment q.schema 16 fx mapped separate schemaLoan
    obtain ⟨old,failed⟩ := reject bad
    refine ⟨e,run,?_⟩
    simp only [failed,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false] at shape
    dsimp only
    rw [if_neg yes,if_neg yes,if_neg yes]
    exact ⟨shape,PreparedSeal.matchResult _ _ 0 false shape,(same (congrArg Prod.fst shape)).trans (congrArg PreparedSeal.address old)⟩

#print axioms outcome
#print axioms compact

open Lean in
run_cmd do
  let frame ← collectAxioms ``FrameSuccess.sealNative
  let start ← collectAxioms ``StartBits.allBytes
  for th in [``forwarded,``compact,``admittedSource,``crcInput,``outcome] do
    for ax in ← collectAxioms th do
      unless frame.contains ax || start.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected prepared frame axiom {ax}"

#print axioms forwarded
end Norito.Release.PreparedFrame
