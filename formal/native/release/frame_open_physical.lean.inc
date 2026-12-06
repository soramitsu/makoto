import OpenRegisters
import CrcFullRead
import FrameOpenMemory

namespace Norito.Release.OpenPhysical
open Norito.Release.FrameOpen Norito.Release.CrcCopy Norito.Release.FrameSuccess
open Norito.Release.HeaderContract
open CrcReadLaneTail (Regs)
open MakotoPkg.m_frame
set_option maxRecDepth 12000

structure Args where
  out : Word
  input : Word
  schema : Word
  cap : Word
  schemaLen : Word
  used : Word
  align : Word
  sp : Int
  slide : Word

def inputBytes (q : Args) (h : Heap) := readInput q.input.toNat q.cap.toNat h
def schemaBytes (q : Args) (h : Heap) := readInput q.schema.toNat q.schemaLen.toNat h
def start (q : Args) (h : Heap) := sourceStart (inputBytes q h) q.align
def pointer (q : Args) (h : Heap) := q.input + start q h
def count (q : Args) (h : Heap) := q.used.toNat-(start q h).toNat
def hit (q : Args) (h : Heap) (ret : Word) :=
  reaches q.input q.schema q.used q.align ret (inputBytes q h) (schemaBytes q h)

structure Loans (q : Args) : Prop where
  inputBound : q.input ≤ (18446744073709551615:Word)-q.cap
  schemaBound : q.schema ≤ (18446744073709551615:Word)-q.schemaLen
  nonnull : q.cap=0 ∨ q.input≠0
  resultBound : q.out.toNat+24 ≤ 2^64
  resultInput : q.out.toNat+24≤q.input.toNat ∨ q.input.toNat+q.cap.toNat≤q.out.toNat
  resultSchema : q.out.toNat+24≤q.schema.toNat ∨ q.schema.toNat+q.schemaLen.toNat≤q.out.toNat
  resultPrivate : (q.out.toNat:Int)+24≤q.sp-160 ∨ q.sp≤(q.out.toNat:Int)
  inputPrivate : (q.input.toNat:Int)+q.cap.toNat≤q.sp-160 ∨ q.sp≤(q.input.toNat:Int)
  schemaPrivate : (q.schema.toNat:Int)+q.schemaLen.toNat≤q.sp-160 ∨ q.sp≤(q.schema.toNat:Int)

theorem inputBound {q} (dom : Loans q) : q.input.toNat+q.cap.toNat<2^64 := by
  have raw := dom.inputBound
  have max : q.cap ≤ (18446744073709551615 : Word) := by exact Nat.le_pred_of_lt q.cap.isLt
  change q.input.toNat ≤ ((18446744073709551615:Word)-q.cap).toNat at raw
  rw [BitVec.toNat_sub_of_le max] at raw
  have top : (18446744073709551615:Word).toNat = 18446744073709551615 := rfl
  omega

theorem selected {q h} (dom : Loans q) (ret : Word) :
    hit q h ret=true ↔ beforeCrc (inputBytes q h) (schemaBytes q h) q.used q.align ∧ start q h<q.used := by
  let xs := inputBytes q h
  let ys := schemaBytes q h
  have xl : xs.length=q.cap.toNat := by simp [xs,inputBytes,readInput]
  have yl : ys.length=q.schemaLen.toNat := by simp [ys,schemaBytes,readInput]
  have xw : wordLen xs=q.cap := by simp [wordLen,xl]
  have yw : wordLen ys=q.schemaLen := by simp [wordLen,yl]
  exact reachesIff _ _ _ _ _ xs ys (xl ▸ q.cap.isLt) (yl ▸ q.schemaLen.isLt)
    (xw ▸ dom.inputBound) (yw ▸ dom.schemaBound) (xw ▸ dom.nonnull)


def captured (q : Args) (h : Heap) (ret : Word) :=
  let xs:=inputBytes q h
  let hd:=bounded xs (schemaBytes q h)
  OpenRegisters.capture q.input q.schema q.cap q.schemaLen q.used q.align hd.tag hd.layout hd.size hd.check
    (paddingFlag xs (start q h)) ret

theorem registers {q h} (dom : Loans q) (ret : Word) :
    (captured q h ret).taken=hit q h ret ∧
    (hit q h ret=true → (captured q h ret).destination=0 ∧ (captured q h ret).source=pointer q h ∧
      (captured q h ret).length.toNat=count q h) := by
  let xs:=inputBytes q h
  let ys:=schemaBytes q h
  let hd:=bounded xs ys
  have xl : xs.length=q.cap.toNat := by simp [xs,inputBytes,readInput]
  have yl : ys.length=q.schemaLen.toNat := by simp [ys,schemaBytes,readInput]
  have xw : wordLen xs=q.cap := by simp [wordLen,xl]
  have yw : wordLen ys=q.schemaLen := by simp [wordLen,yl]
  have abi := nativeABI q.input q.schema q.align xs ys (xl ▸ q.cap.isLt) (yl ▸ q.schemaLen.isLt)
      (xw ▸ dom.inputBound) (yw ▸ dom.schemaBound) (xw ▸ dom.nonnull)
  rw [xw,yw] at abi
  have obs := OpenRegisters.selected q.input q.schema q.cap q.schemaLen q.used q.align hd.tag hd.layout hd.size hd.check
    (paddingFlag xs (start q h)) ret abi
  let active := called q.input q.schema q.cap q.schemaLen q.used q.align hd.tag hd.layout hd.size hd.check
    (paddingFlag xs (start q h)) ret
  have activeEq : hit q h ret=active := by
    change called q.input q.schema (wordLen xs) (wordLen ys) _ _ _ _ _ _ _ _=_
    rw [xw,yw];rfl
  change ((captured q h ret).taken == active && (!active || ((captured q h ret).destination == 0 &&
    (captured q h ret).source == q.input+FramePrimitives.offsetValue (hd.layout.setWidth 32) q.align &&
    (captured q h ret).length == q.used-FramePrimitives.offsetValue (hd.layout.setWidth 32) q.align)))=true at obs
  obtain ⟨taken,words⟩ := Bool.and_eq_true_iff.mp obs
  refine ⟨(beq_iff_eq.mp taken).trans activeEq.symm,?_⟩
  intro reached
  have eq : active=true := activeEq ▸ reached
  simp only [eq,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at words
  obtain ⟨before,within⟩ := (selected dom ret).mp reached
  have hdr := headerAt xs ys (xl ▸ q.cap.isLt) (yl ▸ q.schemaLen.isLt)
  rw [if_pos before.2.2.1] at hdr
  have lay : hd.layout=reg (sf_declared (X xs)) := hdr.2.1
  have offset : FramePrimitives.offsetValue (hd.layout.setWidth 32) q.align=start q h := by rw [lay];rfl
  rw [offset] at words
  exact ⟨words.1.1,words.1.2,by rw [words.2,BitVec.toNat_sub_of_le (BitVec.le_of_lt within)];rfl⟩

/-- The public reader's live stack has 96 bytes. Its contents may vary with the
    caller's saves, copied descriptors and the 64-byte nested header frame. The CRC BL
    reserves a further 32 bytes below this already populated frame. -/
def callerStack (q : Args) (h scratch : Heap) : Heap :=
  fun p => if q.sp-160 ≤ p ∧ p<q.sp then scratch p else h p

def afterSave (q : Args) (h scratch : Heap) (d : Nat → Word) :=
  CrcReadEntry.save (callerStack q h scratch) (q.sp-96) d


private theorem window {q h} (dom : Loans q) {ret : Word} (taken : hit q h ret=true) :
    (pointer q h).toNat = q.input.toNat+(start q h).toNat ∧
    (pointer q h).toNat+count q h < 2^64 ∧
    (((pointer q h).toNat:Int)+count q h ≤ q.sp-96-32 ∨ q.sp-96≤((pointer q h).toNat:Int)) ∧
    (start q h).toNat<q.used.toNat ∧ q.used.toNat≤q.cap.toNat := by
  obtain ⟨before,strict⟩ := (selected dom _).mp taken
  have limit := before.2.1
  change q.used.toNat ≤ (inputBytes q h).length at limit
  simp only [inputBytes,readInput,List.length_ofFn] at limit
  change (start q h).toNat < q.used.toNat at strict
  have ub := inputBound dom
  have address : (pointer q h).toNat=q.input.toNat+(start q h).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  refine ⟨address,?_,?_,strict,limit⟩
  · rw [address];unfold count;omega
  · rw [address,Int.natCast_add];unfold count
    rcases dom.inputPrivate with lo|hi
    · left;omega
    · right;omega

private theorem sourceView {q h scratch} (dom : Loans q) {ret : Word} (taken : hit q h ret=true) :
    CrcFullRead.readBytes (callerStack q h scratch) (pointer q h) (count q h) =
      CrcFullRead.readBytes h (pointer q h) (count q h) := by
  obtain ⟨ptr,_,_,lower,upper⟩ := window dom taken
  unfold CrcFullRead.readBytes CrcCopyResult.bytes
  apply List.map_congr_left
  intro i member
  have fits := List.mem_range.mp member
  unfold count at fits
  unfold callerStack
  rw [if_neg]
  rw [ptr,Int.natCast_add]
  rcases dom.inputPrivate with lo|hi <;> omega

/-- Lift a normally returning read on a private scratch heap into the reader
    contract over the original heap and its entire 160-byte call stack. -/
private theorem liftRead {q h scratch ret} {d : Nat → Word} (dom : Loans q)
    (taken : hit q h ret=true)
    (ran : CrcCopyResult.Run (callerStack q h scratch) (pointer q h).toNat none (count q h)
      (q.sp-96-32) 32 ret (afterSave q h scratch d)) :
    RangeRun h q.input (start q h).toNat q.used.toNat (q.sp-160) 160 ret (afterSave q h scratch d) := by
  obtain ⟨ptr,_,_,low,top⟩ := window dom taken
  have privateMem : CrcCopyResult.saved h (afterSave q h scratch d) (q.sp-160) 160 := by
    intro p far
    have callee := CrcReadEntry.privateSave (callerStack q h scratch) (q.sp-96) d p
    rw [show afterSave q h scratch d p = callerStack q h scratch p from callee (by unfold outside at *;omega)]
    unfold callerStack
    rw [if_neg (by unfold outside at far;omega)]
  have input := sourceView (scratch:=scratch) dom taken
  unfold CrcFullRead.readBytes at input
  rw [ptr,Int.natCast_add] at input ran
  apply RangeRun.helper low
  · rcases dom.inputPrivate with lo|hi
    · left;omega
    · right;omega
  · generalize finalEq : afterSave q h scratch d = m at ran privateMem ⊢
    cases ran with
    | shortRead _ _ _ small =>
      rw [input]; exact .shortRead rfl _ privateMem small
    | longRead _ _ _ large read barrett small =>
      rw [input] at read
      exact .longRead rfl _ privateMem large read barrett small
    | shortCopy _ invalid => contradiction
    | longCopy _ invalid => contradiction

inductive Run (q : Args) (h scratch : Heap) (d : Nat → Word) (regs : CrcReadLaneTail.Regs) : Word → Prop
  | bypass (skip : hit q h 0=false) : Run q h scratch d regs 0
  | checksum {ret} (taken : hit q h ret=true)
      (crc : CrcFullRead.Execution (callerStack q h scratch) (captured q h ret).source (captured q h ret).length.toNat
        (q.sp+OpenRegisters.callStack) (q.slide+BitVec.ofNat 64 (OpenRegisters.callPc+4)) d regs ret) : Run q h scratch d regs ret

theorem terminates (q : Args) (h scratch : Heap) (d : Nat → Word) (regs : CrcReadLaneTail.Regs)
    (dom : Loans q) : ∃ ret, Run q h scratch d regs ret := by
  by_cases called : hit q h 0=true
  · obtain ⟨_,mapped,apart,_,_⟩ := window dom called
    obtain ⟨ret,trace,_,_⟩ := CrcFullRead.fromCall (callerStack q h scratch) (pointer q h) (count q h)
      (q.sp-96) (q.slide+18784) d regs mapped apart
    have here := (selected dom ret).mpr ((selected dom 0).mp called)
    obtain ⟨_,src,len⟩ := (registers dom ret).2 here
    exact ⟨ret,.checksum here (by rw [src,len];exact trace)⟩
  · exact ⟨0,.bypass (Bool.eq_false_iff.mpr called)⟩

def Observations (q : Args) (h mem : Heap) (ret : Word) :=
  let xs := inputBytes q h
  let ys := schemaBytes q h
  let actual := machine q.out q.input q.schema q.used q.align ret xs ys
  actual = (true,encodeFrame (expected xs ys q.used q.align)) ∧
    openPost (X xs) (X ys) q.used.toNat q.align.toNat (expected xs ys q.used q.align) ∧
    (∀ i : Nat, i<24 → mem ((q.out+BitVec.ofNat 64 i).toNat:Int) = resultByte (encodeFrame (expected xs ys q.used q.align)) i) ∧
    (∀ p, outside p q.out.toNat 24 → outside p (q.sp-160) 160 → mem p=h p) ∧
    (∀ i < q.cap.toNat, mem ((q.input.toNat:Int)+i)=h ((q.input.toNat:Int)+i)) ∧
    (∀ i < q.schemaLen.toNat, mem ((q.schema.toNat:Int)+i)=h ((q.schema.toNat:Int)+i))

private theorem canonical {q h scratch d regs ret} (run : Run q h scratch d regs ret) (dom : Loans q) :
    Observations q h (writeResult q.out
      (machine q.out q.input q.schema q.used q.align ret (inputBytes q h) (schemaBytes q h)).2
      (afterCalls (hit q h ret) h (afterSave q h scratch d))) ret := by
  let visible := fun j : Word => decide (j.toNat<q.cap.toNat)
  apply FrameOpen.physical q.out q.input q.schema q.cap q.schemaLen q.used q.align ret h
    (afterSave q h scratch d) (q.sp-160) 160 visible (fun _ => 0)
    dom.inputBound dom.schemaBound dom.nonnull (Nat.le_of_lt (inputBound dom))
    dom.resultBound dom.resultInput dom.resultSchema
  · intro i hi;unfold outside;rcases dom.schemaPrivate with lo|hi <;> omega
  · intro j hi;exact decide_eq_true hi
  · intro j live
    have within : j.toNat<q.cap.toNat := of_decide_eq_true live
    have addr : (q.input+j).toNat=q.input.toNat+j.toNat := BitVec.toNat_add_of_lt (by have := inputBound dom;omega)
    rw [addr,Int.natCast_add];unfold outside;rcases dom.inputPrivate with lo|hi <;> omega
  · change hit q h ret=true → RangeRun h q.input (start q h).toNat q.used.toNat (q.sp-160) 160 ret (afterSave q h scratch d)
    intro selectedCall
    cases run with
    | bypass skip => change hit q h 0=true at selectedCall;rw [skip] at selectedCall;contradiction
    | checksum taken crc =>
      obtain ⟨_,mapped,apart,_,_⟩ := window dom taken
      obtain ⟨_,src,len⟩ := (registers dom ret).2 taken
      rw [src,len] at crc
      exact liftRead dom taken (CrcFullRead.refines crc mapped apart)

/-- On a bypass, preceding header and caller saves can still have changed private bytes. -/
def finalHeap (q : Args) (h scratch : Heap) (d : Nat → Word) (ret : Word) :=
  writeResult q.out (machine q.out q.input q.schema q.used q.align ret (inputBytes q h) (schemaBytes q h)).2
    (afterCalls (hit q h ret) (callerStack q h scratch) (afterSave q h scratch d))

theorem returned {q h scratch d regs ret} (run : Run q h scratch d regs ret) (dom : Loans q) :
    Observations q h (finalHeap q h scratch d ret) ret := by
  let raw := (machine q.out q.input q.schema q.used q.align ret (inputBytes q h) (schemaBytes q h)).2
  let original := writeResult q.out raw (afterCalls (hit q h ret) h (afterSave q h scratch d))
  have equal (p : Int) (far : outside p (q.sp-160) 160) : finalHeap q h scratch d ret p=original p := by
    change writeResult q.out raw _ p = writeResult q.out raw _ p
    unfold writeResult afterCalls
    by_cases inside : (q.out.toNat:Int)≤p ∧ p<(q.out.toNat:Int)+24
    · simp only [if_pos inside]
    · simp only [if_neg inside]
      cases hit q h ret
      · change callerStack q h scratch p=h p
        unfold callerStack
        rw [if_neg (by unfold outside at far;omega)]
      · rfl
  obtain ⟨actual,post,bytes,keep,xs,ys⟩ := canonical run dom
  refine ⟨actual,post,?_,?_,?_,?_⟩
  · intro i hi
    have base := dom.resultBound
    have cast : (BitVec.ofNat 64 i).toNat=i := Nat.mod_eq_of_lt (by omega)
    have address : (q.out+BitVec.ofNat 64 i).toNat=q.out.toNat+i := by rw [BitVec.toNat_add_of_lt (by omega),cast]
    rw [equal _ (by rw [address,Int.natCast_add];unfold outside;rcases dom.resultPrivate with lo|hi <;> omega)]
    exact bytes i hi
  · intro p out far;rw [equal _ far];exact keep p out far
  · intro i inside
    rw [equal _ (by unfold outside;rcases dom.inputPrivate with lo|hi <;> omega)]
    exact xs i inside
  · intro i inside
    rw [equal _ (by unfold outside;rcases dom.schemaPrivate with lo|hi <;> omega)]
    exact ys i inside

#print axioms returned
open Lean in
run_cmd do
  let mut allowed := #[`propext, `Classical.choice, `Quot.sound]
  for dep in #[``FrameOpen.physical,``OpenRegisters.selected] do
    for ax in ← collectAxioms dep do allowed := allowed.push ax
  for name in #[``registers,``terminates,``returned] do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "unexpected frame reader axiom {ax}"
end Norito.Release.OpenPhysical
