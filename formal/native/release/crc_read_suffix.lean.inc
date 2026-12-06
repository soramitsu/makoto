import CrcReadEntry

namespace Norito.Release.CrcReadSuffix
open Makoto.Crc64 Makoto.Crc64Fold
open CrcCopy (Mem)
abbrev Byte := BitVec 8

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

GENERATED_IMAGE

/-- The instruction words are compared with encodings with named register,
    signed branch displacement and address operands below. -/
def branch (opcode pc target : Nat) (width shift : Nat) :=
  opcode + ((target-(pc:Int)) % (2^width:Int)).toNat * 2^shift

def adrp (pc dest rd : Nat) :=
  let pages := (((dest/4096:Int)-(pc/4096:Int)) % 2^21).toNat
  0x90000000 + pages%4*2^29 + pages/4*32 + rd

def reg3 (opcode rd rn rm : Nat) := opcode+rd+32*rn+2^16*rm

def entryCode := [branch (0xb4000000+11) 973 111 19 5,
  adrp (helperBase+4*974) tableBase 9,
  0x91000000+(tableBase%4096)*1024+9*32+9]

def bodyCode := [0x38400400+4096+10*32+12, reg3 0x4a000000 12 12 8,
  0x92401c00+12*32+12, reg3 0xf8607800 12 9 12,
  reg3 (0xca400000+8*1024) 8 12 8, 0xf1000000+1024+11*32+11,
  branch (0x54000000+1) 982 976 19 5, branch 0x14000000 983 111 26 0]

def exitCode := [reg3 0xaa200000 0 31 8,0x6d4123e9,0x6cc22beb,0xd65f0000+30*32]

theorem layout : rawEntry=entryCode ∧ rawBody=bodyCode ∧ rawExit=exitCode ∧
    rawExit[1]?=CrcReadEntry.stackWords[2]? ∧ rawExit[2]?=CrcReadEntry.stackWords[3]? := by decide +kernel

/-- The linked table is indexed by the low byte of (W12 EOR W8), after the
    32-bit result is zero extended and ANDed with 255. -/
def index (w : Word) (b : Byte) : Byte := ((((b.setWidth 32 ^^^ w.setWidth 32).setWidth 64 : Word) &&& 255).setWidth 8)
def stepCRC (w : Word) (b : Byte) : Word := table (index w b) ^^^ (w >>> (8:Nat))

theorem tableValue (b : Byte) : table b=advance 8 (b.setWidth 64) := by
  revert b; decide +kernel

private theorem indexEq (w : Word) (b : Byte) : index w b=(w ^^^ b.setWidth 64).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have low : ∀ k : Fin 8, (255#8).getLsbD k.val=true := by decide +kernel
  simp [index,bound,show i<64 by omega,Bool.xor_comm]
  intro _; exact low ⟨i,bound⟩

private def byByte (x : Word) := advance 8 ((x.setWidth 8).setWidth 64) ^^^ (x >>> (8:Nat))

private theorem splitByte (x : Word) : byByte x=advance 8 x := by
  apply linear_ext byByte (advance 8) _ (advance_xor 8) _ x
  · intro a b
    simp only [byByte,BitVec.setWidth_xor,advance_xor,BitVec.ushiftRight_xor_distrib]
    ac_rfl
  · decide +kernel

theorem stepCorrect (w : Word) (b : Byte) : stepCRC w b=byteUpdate w b := by
  have small : ∀ b : Byte, (b.setWidth 64 : Word) >>> (8:Nat)=0 := by decide +kernel
  have reduce := splitByte (w ^^^ b.setWidth 64)
  simpa only [stepCRC,tableValue,indexEq,byteUpdate,byByte,BitVec.ushiftRight_xor_distrib,
    small,show ∀ x : Word, x ^^^ 0=x by intro x; simp [Word]] using reduce

structure State where
  x8 : Word
  x10 : Int
  x11 : Nat
  sp : Int
  lr : Word

/-- Registers returned by the epilogue. Each restored D lane is observable
    bytewise; X30 supplies the actual return address. There are no stores. -/
structure Returned where
  x0 : Word
  x10 : Int
  x11 : Nat
  sp : Int
  pc : Word
  d : Nat → Nat → Byte

def returned (m : Mem) (s : State) (incoming : Nat → Nat → Byte) : Returned :=
  ⟨~~~s.x8,s.x10,s.x11,s.sp+32,s.lr,fun r j =>
    if 8≤r ∧ r≤11 then m (s.sp+((11-r)*8+j:Nat)) else incoming r j⟩

def iteration (m : Mem) (s : State) : State :=
  {s with x8:=stepCRC s.x8 (m s.x10), x10:=s.x10+1, x11:=s.x11-1}

/-- Big steps between the physical branch/loop/epilogue blocks. The image
    encodings include both branch targets, every live operand and both LDPs. -/
inductive Run (m : Mem) (incoming : Nat → Nat → Byte) : Nat → State → List Int → Returned → Prop
  | zero (code : rawEntry=entryCode) (test : s.x11=0)
      (next : Run m incoming 111 s reads out) : Run m incoming 973 s reads out
  | init (code : rawEntry=entryCode) (test : s.x11≠0)
      (next : Run m incoming 976 s reads out) : Run m incoming 973 s reads out
  | loop (code : rawBody=bodyCode) (more : 1<s.x11)
      (next : Run m incoming 976 (iteration m s) reads out) : Run m incoming 976 s (s.x10::reads) out
  | last (code : rawBody=bodyCode) (one : s.x11=1)
      (next : Run m incoming 111 (iteration m s) reads out) : Run m incoming 976 s (s.x10::reads) out
  | exit (code : rawExit=exitCode) : Run m incoming 111 s [] (returned m s incoming)

def addresses (base : Int) (n : Nat) := (List.range n).map (fun i : Nat => base+i)
def finished (m : Mem) (s : State) : State :=
  {s with x8 := (CrcCopyResult.bytes m s.x10 s.x11).foldl byteUpdate s.x8,
          x10 := s.x10+s.x11, x11:=0}

private theorem addressCons (base : Int) (n : Nat) :
    addresses base (n+1)=base::addresses (base+1) n := by
  simp only [addresses,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp [Function.comp]; omega

theorem memoryBytes (m : Mem) (base : Int) (n : Nat) :
    (addresses base n).map m = CrcCopyResult.bytes m base n := by
  simp [addresses,CrcCopyResult.bytes,List.map_map,Function.comp]

private theorem finishes (m : Mem) (s : State) (positive : 0<s.x11) :
    finished m (iteration m s)=finished m s := by
  have len : s.x11=s.x11-1+1 := by omega
  have bs := congrArg (List.map m) (addressCons s.x10 (s.x11-1))
  simp only [← len,List.map_cons,memoryBytes] at bs
  unfold finished iteration
  simp only [bs,List.foldl_cons,stepCorrect]
  congr 1 <;> omega

private theorem fromLoop (m : Mem) (d : Nat → Nat → Byte) (s : State) (nonzero : 0<s.x11) :
    Run m d 976 s (addresses s.x10 s.x11) (returned m (finished m s) d) := by
  have len : s.x11=s.x11-1+1 := by omega
  rw [show addresses s.x10 s.x11=s.x10::addresses (s.x10+1) (s.x11-1) by
    conv => lhs; rw [len]; rw [addressCons]]
  rw [← finishes m s nonzero]
  by_cases more : 1<s.x11
  · exact .loop layout.2.1 more (fromLoop m d (iteration m s) (by simp [iteration];omega))
  · have one : s.x11=1 := by omega
    have empty : addresses (s.x10+1) (s.x11-1)=[] := by simp [addresses,one]
    rw [empty]
    have equal : finished m (iteration m s)=iteration m s := by simp [finished,iteration,one,CrcCopyResult.bytes]
    rw [equal]
    exact .last layout.2.1 one (.exit layout.2.2.1)
termination_by s.x11
decreasing_by simp [iteration];omega

theorem fromBarrett (m : Mem) (incoming : Nat → Nat → Byte) (s : State) (tail : s.x11<16) :
    let out := returned m (finished m s) incoming
    Run m incoming 973 s (addresses s.x10 s.x11) out ∧
    out.x0=CrcCopyResult.tailReg (CrcCopyResult.bytes m s.x10 s.x11) s.x8 ∧
    out.x10=s.x10+s.x11 ∧ out.x11=0 ∧ out.sp=s.sp+32 ∧ out.pc=s.lr := by
  dsimp only
  constructor
  · by_cases zero : s.x11=0
    · have empty : addresses s.x10 s.x11=[] := by simp [addresses,zero]
      have endState : finished m s=s := by cases s; simp_all [finished,CrcCopyResult.bytes]
      rw [empty,endState];exact .zero layout.1 zero (.exit layout.2.2.1)
    · exact .init layout.1 zero (fromLoop _ _ _ (by omega))
  · have len : (CrcCopyResult.bytes m s.x10 s.x11).length=s.x11 := by simp [CrcCopyResult.bytes]
    have tailLaw := CrcEdgeRegs.result .tail ⟨s.x11,tail⟩ s.x8
      (CrcCopyResult.bytes m s.x10 s.x11) (by simpa [CrcEdgeRegs.size] using len)
    refine ⟨?_,rfl,rfl,rfl,rfl⟩
    simpa [CrcCopyResult.tailReg,returned,finished,len] using tailLaw.symm

/-- Relative cursor arithmetic represents the ARM64 word increment exactly
    throughout a mapped, nonwrapping input or private stack region. -/
theorem nativeAddress (base : Int) (delta : Nat) (nonnegative : 0≤base) (mapped : base+delta<2^64) :
    (BitVec.ofInt 64 base + BitVec.ofNat 64 delta).toNat=(base+delta).toNat := by
  have positive : 0≤base+delta := by omega
  have small : base<(2^64:Int) := by omega
  have reduced : base%(2^64:Int)=base := Int.emod_eq_of_lt nonnegative small
  have first : (BitVec.ofInt 64 base).toNat=base.toNat := by simpa only [BitVec.toNat_ofInt] using congrArg Int.toNat reduced
  rw [BitVec.toNat_add,first,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show delta<2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat+delta<2^64 by omega)]
  omega

theorem nativeRemaining (n : Fin 16) (positive : 0<n.val) :
    (BitVec.ofNat 64 n.val - 1).toNat=n.val-1 := by revert positive n; decide +kernel

theorem savedLanes (orig : Mem) (callerSP : Int) (old : Nat → Word) (current : Nat → Nat → Byte)
    (s : State) (frame : s.sp=callerSP-32) (r j : Nat) (reg : 8≤r ∧ r≤11) (byte : j<8) :
    (returned (CrcReadEntry.save orig callerSP old) (finished (CrcReadEntry.save orig callerSP old) s) current).d r j =
      (old r).extractLsb' (8*j) 8 := by
  simpa [returned,finished,reg,frame] using CrcReadEntry.restoreByte orig callerSP old r j reg byte

/-- Project the physical suffix loaded from the incremented X10 back into
    the original caller byte stream. -/
theorem dropBytes (m : Mem) (base : Int) (n used : Nat) :
    (CrcCopyResult.bytes m base n).drop used = CrcCopyResult.bytes m (base+used) (n-used) := by
  apply List.ext_getElem
  · simp [CrcCopyResult.bytes]
  · intro i a b; simp [CrcCopyResult.bytes]; congr 1; omega

private theorem privateBytes (orig : Mem) (src sp : Int) (n : Nat) (old : Nat → Word)
    (disjoint : src+n≤sp-32 ∨ sp≤src) :
    CrcCopyResult.bytes (CrcReadEntry.save orig sp old) src n = CrcCopyResult.bytes orig src n := by
  apply List.map_congr_left
  intro i member
  have bound := List.mem_range.mp member
  apply CrcReadEntry.privateSave
  unfold CrcCopy.outside;omega

theorem fromWindow (orig : Mem) (src sp : Int) (n consumed : Nat) (x8 lr : Word)
    (old : Nat → Word) (incoming : Nat → Nat → Byte) (within : consumed≤n)
    (tail : n-consumed<16) (disjoint : src+n≤sp-32 ∨ sp≤src) :
    let m := CrcReadEntry.save orig sp old
    let s : State := ⟨x8,src+consumed,n-consumed,sp-32,lr⟩
    let out := returned m (finished m s) incoming
    Run m incoming 973 s (addresses (src+consumed) (n-consumed)) out ∧
    out.x0=CrcCopyResult.tailReg ((CrcCopyResult.bytes orig src n).drop consumed) x8 ∧
    out.x10=src+n ∧ out.x11=0 ∧ out.sp=sp ∧ out.pc=lr ∧
    ∀ r j, 8≤r ∧ r≤11 → j<8 → out.d r j=(old r).extractLsb' (8*j) 8 := by
  dsimp only
  let m := CrcReadEntry.save orig sp old
  let s : State := ⟨x8,src+consumed,n-consumed,sp-32,lr⟩
  obtain ⟨ran,ret,_,count,_,returnTo⟩ := fromBarrett m incoming s tail
  refine ⟨ran,?_,?_,count,?_,returnTo,?_⟩
  · rw [← privateBytes orig src sp n old disjoint,dropBytes]; exact ret
  · change src+consumed+(n-consumed:Nat)=src+n; omega
  · change sp-32+32=sp;omega
  · intro r j reg byte; exact savedLanes orig sp old incoming s rfl r j reg byte

#print axioms fromWindow
open Lean in
run_cmd do
  for th in #[``layout,``fromBarrett,``nativeAddress,``nativeRemaining,``savedLanes,``fromWindow] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected CRC suffix axiom {ax}"
end Norito.Release.CrcReadSuffix
