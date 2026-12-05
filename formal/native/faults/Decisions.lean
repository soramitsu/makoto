import Diagnostics

namespace Norito.Native.Diagnostics

def encoderBeginWords : List Nat := [
  0xaa0103e9,0xaa0003e8,0xf9400800,0xf9401101,0x3940610a,0x3400004a,0xd65f03c0,0xf940052a,
  0xb9400109,0x340001c9,0xeb00015f,0x540001e9,0x5280002a,0xab00014a,0x54000262,0xf900090a,
  0x3940650a,0x7100053f,0x7a401940,0x1a9f07e9,0x39006509,0xf9001100,0xd65f03c0,0xeb00014a,
  0xfa482940,0x540000a2,0x52800029,0x39006109,0xf9001100,0xd65f03c0,0x5280010a,0xab00014a,
  0x54fffde3,0xa9bf7bfd,0x910003fd]
def payloadBeginWords : List Nat := [
  0xf9400408,0x34000102,0xeb01011f,0x54000129,0x52800028,0xab010101,0x54000182,0x52800020,
  0xd65f03c0,0xeb010108,0xfa482900,0x54000082,0xd2800000,0xd2800001,0xd65f03c0,0x52800108,
  0xab010101,0x54fffec3,0xa9bf7bfd,0x910003fd]

def beginGuard (encoder : Bool) (pc : Nat) (code : List Nat) : Option Nat := do
  guard (code == if encoder then encoderBeginWords else payloadBeginWords)
  let j := if encoder then 14 else 6
  let (.hs, frame) ← bcond (pc+4*j) code[j]! | none
  guard (frame+8 == pc+code.length*4)
  return frame+8

/-- The compact add executes only after cursor < length. The fixed-width add
executes only after SUBS/CCMP established at least eight remaining bytes. -/
def beginFault (encoder fixed halted : Bool) (cursor length : Nat) : Bool :=
  if encoder && halted then false else
  if fixed then if cursor ≤ length ∧ 8 ≤ length-cursor then arithTaken .add cursor 8 else false
  else if cursor < length then arithTaken .add cursor 1 else false

def sourceBeginFault (fixed : Bool) (cursor length : Nat) : Bool :=
  let width := if fixed then 8 else 1
  if cursor ≤ length ∧ width ≤ length-cursor then decide (2^64 ≤ cursor+width) else false

theorem sourceBeginNever (fixed : Bool) (cursor length : BitVec 64) :
    sourceBeginFault fixed cursor.toNat length.toNat = false := by
  have h := length.isLt
  cases fixed <;> simp [sourceBeginFault] <;> omega

theorem beginNever (encoder fixed halted : Bool) (cursor length : BitVec 64) :
    beginFault encoder fixed halted cursor.toNat length.toNat = false := by
  have h := length.isLt
  unfold beginFault
  split
  · rfl
  split
  · split
    · simp [arithTaken,Nat.mod_eq_of_lt (by omega : cursor.toNat+8 < 2^64)]
    · rfl
  · split
    · simp [arithTaken,Nat.mod_eq_of_lt (by omega : cursor.toNat+1 < 2^64)]
    · rfl

def mapRoute (pc data target : Nat) (head count tests selected : List Nat) : Option (Nat × Nat) := do
  guard (head.length == 29 && head.take 4 == [0xd10343ff,0xa90b4ff4,0xa90c7bfd,0x910303fd] &&
    head[4]! &&& 0x9f00001f == 0x90000008 && head[5]! &&& 0xffc003ff == 0xfd400100 &&
    (← page (pc+16) head[4]!) + 8*bits head[5]! 10 12 == data &&
    (head.drop 6).take 6 == [0xd10143b3,0xbc1e03a0,0x52842c48,0x781e43a8,0xb802127f,0xb81d43bf] &&
    head[12]! &&& 0x9f00001f == 0x90000008 && head[13]! &&& 0xffc003ff == 0x3dc00100 &&
    head[14]! &&& 0x9f00001f == 0x90000008 && head[15]! &&& 0xffc003ff == 0x3dc00101 &&
    (head.drop 16).take 9 == [0xad3d87a0,0x52800034,0x381d03b4,0xd10083a8,0x528000c9,0xa903a7e8,0x910123e8,0x9100e3e0,0xd10143a1] &&
    head[25]! &&& 0xfc000000 == 0x94000000 && (← relative (pc+100) (bits head[25]! 0 26) 26 4) == target &&
    (head.drop 26).take 2 == [0x385e03a9,0x92401928] &&
    head[28]! &&& 0xfff8001f == 0x36380009 &&
    (← relative (pc+112) (bits head[28]! 5 14) 14 4) == pc+240)
  guard (count == [0x528000c9,0xcb140129,0xeb49051f,0x540000e9] &&
    tests == [0xf1001a9f,0x54000420,0xb5000408] &&
    selected == [0x5280000c,0x52800029,0x910123ed,0xd1005fae,0x528000cb,0x5280004a,
                 0xb80031df,0xb90001df,0xb90001bf,0xb80031bf,0x3607fc6c])
  let good ← relative (pc+456) (bits selected[10]! 5 14) 14 4
  return (good,pc+460)

/-- Byte 0 is below 128. Count decoding consumes exactly one byte. The caller
preserves the shared byte and the Darwin callee-saved prefix cursor across next_entry. -/
def sourceMapAccepts (count next stop : Nat) : Bool :=
  count ≤ (stop-next)/2 && !(count == 0 && next != stop)

def mapRouteTakesFailure (byte next stop : Nat) : Bool :=
  let count := byte &&& 127
  let success := count ≤ (stop-next) >>> 1 && (next == stop || count != 0)
  !success

def putWideWords : List Nat := [
  0xa9bf7bfd,0x910003fd,0xf940040a,0xeb010148,0xfa502900,0x540000a2,0xd2800000,0xd2800001,
  0xa8c17bfd,0xd65f03c0,0xf9400008,0xf8216902,0xb100203f,0x540008a2,0x91002029,0xeb09014b,
  0xfa482960,0x54000542,0xeb09014a,0x9a8a33ea,0x540003a9,0x8b09010b,0x39000163,0xf100055f,
  0x54000320,0xd348fc6c,0x3900056c,0xf100095f,0x540002a0,0xd350fc6c,0x3900096c,0xf1000d5f,
  0x54000220,0xd358fc6c,0x39000d6c,0xf100115f,0x540001a0,0xd360fc6c,0x3900116c,0xf100155f,
  0x54000120,0xd368fc6c,0x3900156c,0xf100195f,0x540000a0,0xd370fc6c,0x3900196c,0xf1001d5f,
  0x54000321,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x8b09010a,0x39000143,0xd348fc6b,0x3900054b,0xd350fc6b,
  0x3900094b,0xd358fc6b,0x39000d4b,0xd360fc6b,0x3900114b,0xd368fc6b,0x3900154b,0xd370fc6b,
  0x3900194b,0x8b090108,0xd378fc69,0x39001d09,0xb100403f,0x540001e2,0x91004021,0x52800020,
  0xa8c17bfd,0xd65f03c0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0]
def getWideWords : List Nat := [
  0xa9bf7bfd,0x910003fd,0xf940040c,0xeb0c005f,0x540000a9,0x6f00e400,0xad000100,0xa8c17bfd,
  0xd65f03c0,0xeb010049,0x54ffff63,0xf1003d3f,0x54ffff29,0xb1001c3f,0x54000942,0x91001c2d,
  0xeb0c01bf,0x540007a2,0x9100182e,0xeb0c01df,0x54000742,0x91002029,0x91003c2a,0xeb09015f,
  0x54000803,0xeb0c015f,0x54000682,0x9100382b,0xeb0c017f,0x54000622,0xf940000c,0x386d698d,
  0x386e698e,0x53185dce,0x2a0d41cd,0x8b01018e,0x394015cf,0x2a0f01ad,0x394011cf,0xd370bdad,
  0xaa0f21ad,0x39400dcf,0xaa0f01ad,0x394009cf,0xd378ddef,0xaa0d41ed,0x394005cf,0xaa0f01ad,
  0x394001ce,0xaa0d21cd,0x386a698a,0x386b698b,0x53185d6b,0x2a0a416a,0x8b01018b,0x3940356e,
  0x2a0e014a,0x3940316e,0xd370bd4a,0xaa0e214a,0x39402d6e,0xaa0e014a,0x3940296e,0xd378ddce,
  0xaa0a41ca,0x3940256b,0x38696989,0xaa0b014a,0xb800111f,0xb900051f,0xaa0a2129,0x5280002a,
  0x3900010a,0x9100402a,0xa900a50d,0xf9000d0a,0xa8c17bfd,0xd65f03c0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,
  0x0,0x0]

/-- A zero run stands for one already-checked ten-word stderr/exit block with its
own address and source identity. All other instruction words are checked verbatim. -/
def wideCode (put : Bool) (code : List Nat) := code == if put then putWideWords else getWideWords

def wideTaken (put : Bool) (cursor stop len : Nat) : Bool :=
  if put then
    if cursor ≤ len ∧ 16 ≤ len-cursor then
      let second := (cursor+8) % 2^64
      if arithTaken .add cursor 8 then true
      else if ¬ (second ≤ len ∧ 8 ≤ len-second) then true
      else arithTaken .add cursor 16
    else false
  else if stop ≤ len ∧ cursor ≤ stop ∧ 15 < stop-cursor then
    arithTaken .add cursor 7 || len ≤ (cursor+7) % 2^64 || len ≤ (cursor+6) % 2^64 ||
      (cursor+15) % 2^64 < (cursor+8) % 2^64 || len ≤ (cursor+15) % 2^64 || len ≤ (cursor+14) % 2^64
  else false

theorem wideNever (put : Bool) (at_ stop length : BitVec 64) :
    wideTaken put at_.toNat stop.toNat length.toNat = false := by
  have size := length.isLt
  cases put <;> unfold wideTaken <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals split
  all_goals first | rfl | skip
  all_goals simp only [arithTaken, Nat.mod_eq_of_lt (by omega : at_.toNat+6 < 2^64),
    Nat.mod_eq_of_lt (by omega : at_.toNat+7 < 2^64),Nat.mod_eq_of_lt (by omega : at_.toNat+8 < 2^64),
    Nat.mod_eq_of_lt (by omega : at_.toNat+14 < 2^64),Nat.mod_eq_of_lt (by omega : at_.toNat+15 < 2^64),
    Nat.mod_eq_of_lt (by omega : at_.toNat+16 < 2^64)]
  all_goals simp <;> omega

theorem sourceWideSafe (at_ limit extent : BitVec 64) (size : limit.toNat ≤ extent.toNat)
    (fits : at_.toNat ≤ limit.toNat ∧ 16 ≤ limit.toNat-at_.toNat) :
    at_.toNat+16 < 2^64 ∧ ∀ j < 16, at_.toNat+j < extent.toNat := by
  have mem := extent.isLt
  constructor
  · omega
  · intro j hj; omega


def readWordWords : List Nat := [
  0xa9bf7bfd,0x910003fd,0xf9400409,0xd100046a,0xf100055f,0xfa488864,0xfa441864,0xfa490042,
  0x540000a9,0xa9007d1f,0xf900091f,0xa8c17bfd,0xd65f03c0,0xeb01004a,0x54ffff63,0xeb0a007f,
  0x54ffff28,0xd280000a,0xf940000b,0x8b0b002b,0xd100056b,0xaa0303ec,0xd100058d,0x8b0101ae,
  0xeb0101df,0x54000223,0xeb0901df,0x54000322,0xd378dd4a,0x386c696c,0xaa0c014a,0xaa0d03ec,
  0xb5fffecd,0xab010069,0x54000382,0xb900051f,0xb800111f,0x5280002b,0x3900010b,0xa900a50a,
  0xa8c17bfd,0xd65f03c0]

def wordRoutes (pc : Nat) (code : List Nat) : Option (Nat × Nat × Nat) := do
  guard (code == readWordWords)
  let (.lo, add) ← bcond (pc+100) code[25]! | none
  let (.hs, bounds) ← bcond (pc+108) code[27]! | none
  let (.hs, endAdd) ← bcond (pc+136) code[34]! | none
  return (add,bounds,endAdd)

abbrev Word := BitVec 64

/-- CCMP's non-executed alternatives are Z for the width checks and C for the
extent check. A fallthrough after B.LS returns None. -/
def wordEntry (w stop len : Word) : Bool :=
  let width12 := w-1 ≤ 1
  let width8 := if width12 then true else w == 8
  let width4 := if width8 then true else w == 4
  if width4 then stop ≤ len else false

theorem wordDispatch (w stop len : Word) : wordEntry w stop len =
    ((w == 1 || w == 2 || w == 4 || w == 8) && decide (stop ≤ len)) := by
  unfold wordEntry Word at *
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

/-- X12 starts at the width. SUB #1 and CBNZ either decrease it within
1..width or advance to the final checked end addition. -/
theorem wordLoopSafe (cursor stop len width : Word)
    (accepted : wordEntry width stop len = true)
    (ordered : cursor.toNat ≤ stop.toNat) (fits : width.toNat ≤ stop.toNat - cursor.toNat) :
    (∀ remaining, 0 < remaining → remaining ≤ width.toNat →
      (cursor.toNat+(remaining-1)) % 2^64 = cursor.toNat+(remaining-1) ∧
      (cursor.toNat+(remaining-1)) % 2^64 < len.toNat ∧ (remaining ≠ 1 → remaining-1 < remaining)) ∧
    ¬ 2^64 ≤ cursor.toNat+width.toNat := by
  rw [wordDispatch] at accepted
  have limit : stop.toNat ≤ len.toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact accepted.2
  have size := len.isLt
  constructor
  · intro rem pos bound
    rw [Nat.mod_eq_of_lt (by omega : cursor.toNat+(rem-1) < 2^64)]
    omega
  · omega

inductive RegOp where
  | add (dst a b : Nat)
  | addImm (dst a k : Nat)
  | subImm (dst a k : Nat)
  deriving DecidableEq,Repr

inductive LiveTest where
  | compare (c : Test) (a b : Nat)
  | zero (a : Nat)
  | carry (a b : Nat)
  | carryImm (a k : Nat)
  deriving DecidableEq,Repr

def regOp (w : Nat) : Option RegOp := do
  let d := bits w 0 5
  let a := bits w 5 5
  guard (d < 31 && a < 31)
  if w &&& 0xffe0fc00 == 0x8b000000 then
    let b := bits w 16 5
    guard (b < 31)
    return .add d a b
  if w &&& 0xffc00000 == 0x91000000 then return .addImm d a (bits w 10 12)
  if w &&& 0xffc00000 == 0xd1000000 then return .subImm d a (bits w 10 12)
  none

/-- Decode every computed operand preceding the comparison or CBZ. For ADDS;
B.LO, the diagnostic is the fallthrough and the no-carry edge returns to the loop. -/
def liveGate (pc : Nat) (code : List Nat) : Option (List RegOp × LiveTest × Nat) := do
  let br :: before := code.reverse | none
  if br &&& 0xff000000 == 0xb4000000 then
    let r := bits br 0 5
    guard (r < 31)
    return (← before.reverse.mapM regOp, .zero r, ← relative pc (bits br 5 19) 19 4)
  let (cond,dst) ← bcond pc br
  let flags :: rest := before | none
  let a := bits flags 5 5
  let b := bits flags 16 5
  guard (a < 31)
  let ops ← rest.reverse.mapM regOp
  if flags &&& 0xffe0fc1f == 0xeb00001f && b < 31 then return (ops,.compare cond a b,dst)
  guard (cond == .lo && dst < pc)
  if flags &&& 0xffe0fc00 == 0xab000000 && b < 31 then return (ops,.carry a b,pc+4)
  if flags &&& 0xffc00000 == 0xb1000000 then return (ops,.carryImm a (bits flags 10 12),pc+4)
  none

def assign (r : Nat → Word) (d : Nat) (v : Word) (i : Nat) : Word := if i == d then v else r i

def regStep (r : Nat → Word) (op : RegOp) : Nat → Word :=
  match op with
  | .add d a b => assign r d (r a + r b)
  | .addImm d a k => assign r d (r a + BitVec.ofNat 64 k)
  | .subImm d a k => assign r d (r a - BitVec.ofNat 64 k)

def wordCompare (t : Test) (x y : Word) : Bool := match t with
  | .eq => x == y | .hs => y ≤ x | .lo => x < y | .hi => y < x | .ls => x ≤ y

def liveTaken (ops : List RegOp) (c : LiveTest) (regs : Nat → Word) : Bool :=
  let r := ops.foldl regStep regs
  match c with
  | .compare t a b => wordCompare t (r a) (r b)
  | .zero a => r a == 0
  | .carry a b => decide (r a + r b < r a)
  | .carryImm a k => decide (r a + BitVec.ofNat 64 k < r a)

theorem sourceAddCarry (a b : Word) : decide (a+b<a) = coreOverflow .add a.toNat b.toNat :=
  arithmeticSelection .add a b


def copyCode : List Nat := [
  0xa9bf7bfd,0x910003fd,0xaa0103e8,0xa9402809,0xa9402c41,0xeb08014c,0xb40001c3,0xfa4c2062,
  0xfa4b9062,0x54000168,0x8b080120,0xeb01001f,0x54000700,0xcb00002c,0xeb01000d,0x9a8c81ac,
  0xeb03019f,0x54000262,0xeb01001f,0x54000689,0xb4000603,0xd100046c,0xeb0c017f,0x9a8c316c,
  0xeb08014d,0x9a8d33ed,0xeb0d019f,0x9a8d318c,0xf101019f,0x540000a3,0x8b09010e,0xcb0101cd,
  0xf10101bf,0x54000102,0xd280000c,0x14000014,0xaa0303e2,0x0,0x52800000,0xa8c17bfd,
  0xd65f03c0,0x9100058c,0xf240158d,0x5280080f,0x9a8d01ed,0xcb0d018c,0x9100802d,0x910081ce,
  0xaa0c03ef,0xad7f05a0,0xacc20da2,0xad3f05c0,0xac820dc2,0xf10101ef,0x54ffff61,0xcb0c016b,
  0x8b0c002d,0x8b080188,0xcb0c006c,0xeb0a011f,0x54000342,0xb40001eb,0x384015ae,0x3828692e,
  0xd100056b,0x91000508,0xf100058c,0x54ffff01,0x52800000,0xa8c17bfd,0xd65f03c0,0xaa0303e2,
  0x0,0x52800000,0xa8c17bfd,0xd65f03c0]


def copyRoutes (pc memcpy memmove : Nat) (code : List Nat) : Option (Nat × Nat) := do
  guard (code.length == 76 && (code.set 37 0 |>.set 72 0) == copyCode)
  let bl1 := code[37]!
  let bl2 := code[72]!
  guard (bl1 &&& 0xfc000000 == 0x94000000 && bl2 &&& 0xfc000000 == 0x94000000 &&
    (← relative (pc+148) (bits bl1 0 26) 26 4) == memcpy &&
    (← relative (pc+288) (bits bl2 0 26) 26 4) == memmove)
  let (.hs, out) ← bcond (pc+240) code[60]! | none
  let cb := code[61]!
  guard (cb &&& 0xff00001f == 0xb400000b)
  return (out,← relative (pc+244) (bits cb 5 19) 19 4)

def copyBytesCode : List Nat := [
  0xa9bf7bfd,0x910003fd,0xaa0103e8,0xa9402809,0xa9400841,0xcb08014b,0xf100005f,0xfa481140,
  0xfa4b2042,0x540001e9,0xb4000702,0xeb08014b,0x9a8b33eb,0xd100044c,0xeb0c017f,0x9a8c316b,
  0xf101017f,0x540000a3,0x8b09010d,0xcb0101ac,0xf101019f,0x540002a2,0xd280000b,0x14000021,
  0x8b080120,0xeb01001f,0x54000500,0xcb00002b,0xeb01000c,0x9a8b818b,0xeb02017f,0x540000e2,
  0xeb01001f,0x54fffd28,0x0,0x52800000,0xa8c17bfd,0xd65f03c0,0x0,0x52800000,
  0xa8c17bfd,0xd65f03c0,0x9100056b,0xf240156c,0x5280080e,0x9a8c01cc,0xcb0c016b,0x9100802c,
  0x910081ad,0xaa0b03ee,0xad7f0580,0xacc20d82,0xad3f05a0,0xac820da2,0xf10101ce,0x54ffff61,
  0x8b0b002c,0x8b080168,0xcb0b004b,0xeb0a011f,0x54000122,0x3840158d,0x3828692d,0x91000508,
  0xf100056b,0x54ffff41,0x52800000,0xa8c17bfd,0xd65f03c0]


def bytesRoutes (pc memcpy memmove : Nat) (code : List Nat) : Option Nat := do
  guard (code.length == 69 && (code.set 38 0 |>.set 34 0) == copyBytesCode)
  let bl1 := code[38]!
  let bl2 := code[34]!
  guard (bl1 &&& 0xfc000000 == 0x94000000 && bl2 &&& 0xfc000000 == 0x94000000 &&
    (← relative (pc+152) (bits bl1 0 26) 26 4) == memcpy &&
    (← relative (pc+136) (bits bl2 0 26) 26 4) == memmove)
  let (.hs,out) ← bcond (pc+240) code[60]! | none
  return out

inductive CopyFault where | input | output deriving DecidableEq,Repr

/-- First failing source iteration. The output BoundsCheck precedes the input
BoundsCheck when the two slices are exhausted on the same iteration. -/
def firstCopy (at_ out input count : Nat) : Option CopyFault :=
  if count ≤ out-at_ ∧ count ≤ input then none
  else if out-at_ ≤ input then some .output else some .input

def scalarCopy (at_ out input : Nat) : Nat → Option CopyFault
  | 0 => none
  | n+1 => if out ≤ at_ then some .output else if input = 0 then some .input else
             scalarCopy ((at_+1)%2^64) out (input-1) n

theorem scalarCopySelection (at_ out input n : Nat) (size : out < 2^64) :
    scalarCopy at_ out input n = firstCopy at_ out input n := by
  induction n generalizing at_ input with
  | zero => simp [scalarCopy,firstCopy]
  | succ n ih =>
    simp only [scalarCopy]
    split
    · rename_i exhausted
      simp [firstCopy,Nat.sub_eq_zero_of_le exhausted]
    split
    · rename_i empty
      subst input
      simp [firstCopy]; omega
    rw [Nat.mod_eq_of_lt (by omega : at_+1 < 2^64),ih]
    unfold firstCopy
    repeat' split
    all_goals first | rfl | omega

def copyPrefix (vector : Bool) (at_ out input n : Nat) : Nat :=
  let m := min (min input (n-1)) (out-at_)
  if vector && 64 ≤ m then
    let r := (m+1)%64
    m+1 - (if r = 0 then 64 else r)
  else 0

theorem copyPrefixLimits (v : Bool) (a o i n : Nat) :
    let k := copyPrefix v a o i n
    k ≤ o-a ∧ k ≤ i ∧ k ≤ n-1 ∧ k%64 = 0 := by
  unfold copyPrefix
  simp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    split <;> omega
  · simp

/-- The native scalar entry may also start at zero when the vector loop would
overlap. Both possibilities share the same first failing Core operation. -/
def copySelection (fast vector : Bool) (a o i n : Nat) : Option CopyFault :=
  if n = 0 then none else
  if fast && (a ≤ o ∧ n ≤ o-a ∧ n ≤ i) then none else
  let k := copyPrefix vector a o i n
  scalarCopy ((a+k)%2^64) o (i-k) (n-k)

theorem copyFromEntry (fast vector : Bool) (at_ out input count : Word) :
    copySelection fast vector at_.toNat out.toNat input.toNat count.toNat =
      firstCopy at_.toNat out.toNat input.toNat count.toNat := by
  have mem := out.isLt
  have cursor := at_.isLt
  have ⟨ho,hi,hn,_⟩ := copyPrefixLimits vector at_.toNat out.toNat input.toNat count.toNat
  unfold copySelection
  split
  · rename_i empty; simp [firstCopy,empty]
  split
  · rename_i fastPath
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fastPath
    simp [firstCopy,fastPath.2.2]
  dsimp only
  have fitsIndex : at_.toNat + copyPrefix vector at_.toNat out.toNat input.toNat count.toNat < 2^64 := by omega
  rw [Nat.mod_eq_of_lt fitsIndex,scalarCopySelection _ _ _ _ mem]
  unfold firstCopy
  repeat' split
  all_goals first | rfl | omega

theorem sourceCopyOutput (a o i n : Nat) : firstCopy a o i n = some .output ↔
    ∃ j < n, (∀ k < j, a+k < o ∧ k < i) ∧ o ≤ a+j := by
  constructor
  · intro h
    unfold firstCopy at h
    split at h
    · contradiction
    split at h
    · refine ⟨o-a,by omega,?_,by omega⟩
      intro k sub; omega
    · contradiction
  · rintro ⟨j,hj,past,invalid⟩
    have eq : j = o-a := by
      by_cases j = 0
      · omega
      · have prev := past (j-1) (by omega); omega
    have enough : j ≤ i := by
      by_cases j=0
      · omega
      · have prev := past (j-1) (by omega); omega
    simp [firstCopy, show ¬ (n ≤ o-a ∧ n ≤ i) by omega, show o-a ≤ i by omega]

theorem sourceCopyInput (a o i n : Nat) : firstCopy a o i n = some .input ↔
    ∃ j < n, (∀ k < j, a+k < o ∧ k < i) ∧ a+j < o ∧ i ≤ j := by
  constructor
  · intro h
    unfold firstCopy at h
    split at h
    · contradiction
    split at h
    · contradiction
    · refine ⟨i,by omega,?_,by omega,by omega⟩
      intro k sub; omega
  · rintro ⟨j,hj,past,valid,invalid⟩
    simp [firstCopy,show ¬ (n ≤ o-a ∧ n ≤ i) by omega,show ¬o-a ≤ i by omega]


/-- copy_bytes copies the entire input. The input bound therefore cannot win
before the iteration count expires, including after skipping a vector prefix. -/
theorem copyBytesSelection (fast vector : Bool) (at_ out count : Word) :
    copySelection fast vector at_.toNat out.toNat count.toNat count.toNat =
    (if count.toNat ≤ out.toNat-at_.toNat then none else some .output) := by
  rw [copyFromEntry]
  by_cases fit : count.toNat ≤ out.toNat-at_.toNat
  · simp [firstCopy,fit]
  · simp [firstCopy,fit,show out.toNat-at_.toNat ≤ count.toNat by omega]

end Norito.Native.Diagnostics
