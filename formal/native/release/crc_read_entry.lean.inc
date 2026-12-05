import CrcReadLaneTail

namespace Norito.Release.CrcReadEntry
open Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Machine
open CrcLaneDecode (remW)
open CrcReadLaneTail (Regs)

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

structure WideForm where
  offset : Wide
  rows : List (List Wide)
  deriving Inhabited

def dot (w : Word) : Nat → List Wide → Wide
  | _,[] => 0
  | i,c::cs => (if w.getLsbD i then c else 0) ^^^ dot w (i+1) cs

def sums : List Word → List (List Wide) → Wide
  | x::xs, cs::rows => dot x 0 cs ^^^ sums xs rows
  | _,_ => 0

def WideForm.eval (f : WideForm) (vs : List Word) := f.offset ^^^ sums vs f.rows

def project (f : WideForm) : CrcAffine.Forms := ⟨remW f.offset,f.rows.map (List.map remW)⟩

private theorem remZero : remW 0 = 0 := by decide +kernel
private theorem remXor (a b : Wide) : remW (a ^^^ b) = remW a ^^^ remW b := by
  simp only [remW,laneRemainder,lo,hi,BitVec.setWidth_xor,BitVec.extractLsb'_xor,advance_xor]
  ac_rfl

private theorem dotRem (w : Word) (i : Nat) (cs : List Wide) :
    CrcAffine.dot w i (cs.map remW) = remW (dot w i cs) := by
  induction cs generalizing i with
  | nil => exact remZero.symm
  | cons c cs ih =>
    simp only [List.map_cons,CrcAffine.dot,dot,remXor,ih]
    split <;> simp only [remZero]

private theorem sumRem (vs : List Word) (rows : List (List Wide)) :
    CrcAffine.sums vs (rows.map (List.map remW)) = remW (sums vs rows) := by
  induction vs generalizing rows with
  | nil => exact remZero.symm
  | cons v vs ih =>
    cases rows with
    | nil => exact remZero.symm
    | cons row rows => simp only [List.map_cons,CrcAffine.sums,sums,remXor,dotRem,ih]

theorem physicalRemainder (f : WideForm) (vs : List Word) :
    remW (f.eval vs) = (project f).eval vs := by
  simp only [project,WideForm.eval,CrcAffine.Forms.eval,remXor,sumRem]

GENERATED_REGISTERS

/-- Decode a D-register load/store pair relative to the original stack pointer.
    The trace records (load, D register, byte offset) for each transfer. -/
abbrev StackAccess := Bool × Nat × Int

def stackTrace : List Nat → Int → Option (Int × List StackAccess)
  | [], sp => some (sp,[])
  | w::ws, sp => do
    if w / 2^25 ≠ 0x36 ∨ (w/32)%32 ≠ 31 then none else
      let mode := (w / 2^23)%4
      if mode=0 then none else
        let imm : Nat := (w / 2^15)%128
        let delta : Int := 8*(if imm<64 then (imm:Int) else (imm:Int)-128)
        let addr := if mode=1 then sp else sp+delta
        let load := (w / 2^22)%2=1
        let resumed ← stackTrace ws (if mode=2 then sp else sp+delta)
        return (resumed.1,(load,w%32,addr)::(load,(w/1024)%32,addr+8)::resumed.2)

theorem stackLayout : stackTrace stackWords 0 = some (0,
    [(false,11,-32),(false,10,-24),(false,9,-16),(false,8,-8),
     (true,9,-16),(true,8,-8),(true,11,-32),(true,10,-24)]) := by decide +kernel

def values (bs : List CrcAffine.Byte) : List Word := bs.reverse.map (·.setWidth 64)

private theorem shortRows (r : Fin 16) : shortResult r.val=CrcEdgeRegs.observed .short r.val := by
  revert r; decide +kernel

private theorem wideRows (r : Fin 16) : project (initialQ1 r.val)=CrcEdgeRegs.observed .long r.val := by
  revert r; decide +kernel

/-- Physical SIMD register Q1 and the coefficient registers at the vector dispatch.
    The decoded prologue determines the observed registers; all other registers
    may take arbitrary values at this interface. -/
def vectorRegs (other : Regs) (src : Word) (n : Nat) (pre : List CrcAffine.Byte) : Regs :=
  ⟨fun i => if i=8 ∨ i=9 ∨ i=12 ∨ i=13 then constants i else if i=10 then src+BitVec.ofNat 64 (CrcCopyResult.head n)
    else if i=11 then BitVec.ofNat 64 (n-CrcCopyResult.head n) else other.x i,
   fun i => if i=0 then q0 else if i=1 then (initialQ1 (n%16)).eval (values pre) else other.v i⟩

theorem vectorEntry (other : Regs) (src : Word) (n : Nat) (pre : List CrcAffine.Byte) :
    let v := vectorRegs other src n pre
    CrcReadLaneTail.coeffs v ∧ remW (v.v 1)=CrcCopyResult.seed pre (n%16) := by
  refine ⟨?_,?_⟩
  · change constants 12=foldToWord ∧ constants 9=reciprocal ∧ constants 8=reductionPolynomial ∧
      constants 13=CrcReadLaneTail.lowK ∧ hi q0=CrcReadLaneTail.highK
    decide +kernel
  change remW ((initialQ1 (n%16)).eval (values pre))=_
  rw [physicalRemainder,wideRows ⟨n%16,by omega⟩]
  simp [CrcCopyResult.seed,CrcEdgeRegs.register,values]

/-- x10 advances by the consumed bytes and x11 carries the unprocessed count. -/
theorem cursor (other : Regs) (src : Word) (n : Nat) (pre : List CrcAffine.Byte)
    (long : 16≤n) (mapped : src.toNat+n<2^64) :
    let v := vectorRegs other src n pre
    (v.x 10).toNat=src.toNat+CrcCopyResult.head n ∧ (v.x 11).toNat=n-CrcCopyResult.head n := by
  have room : CrcCopyResult.head n≤n := by
    unfold CrcCopyResult.head CrcEdgeRegs.size
    split <;> omega
  change (src+BitVec.ofNat 64 (CrcCopyResult.head n)).toNat=_ ∧ (BitVec.ofNat 64 _).toNat=_
  simp [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show CrcCopyResult.head n<2^64 by omega),
    Nat.mod_eq_of_lt (show src.toNat+CrcCopyResult.head n<2^64 by omega),
    Nat.mod_eq_of_lt (show n-CrcCopyResult.head n<2^64 by omega)]

/-- STP D11,D10,[SP,#-32]! and STP D9,D8,[SP,#16] write four
    little-endian lanes. The return sequence reloads those same 32 bytes. -/
def save (h : CrcCopy.Mem) (sp : Int) (d : Nat → Word) : CrcCopy.Mem := fun addr =>
  if sp-32≤addr ∧ addr<sp then
    let i := (addr-(sp-32)).toNat
    (d (11-i/8)).extractLsb' (8*(i%8)) 8
  else h addr

theorem privateSave (h : CrcCopy.Mem) (sp : Int) (d : Nat → Word) :
    CrcCopyResult.saved h (save h sp d) (sp-32) 32 := by
  intro p visible
  unfold CrcCopy.outside at visible
  exact if_neg (by omega)

theorem restoreByte (h : CrcCopy.Mem) (sp : Int) (d : Nat → Word) (r j : Nat)
    (reg : 8≤r ∧ r≤11) (byte : j<8) :
    save h sp d (sp-32+((11-r)*8+j : Nat))=(d r).extractLsb' (8*j) 8 := by
  let i := (11-r)*8+j
  have bounds : i<32 := by dsimp [i];omega
  change save h sp d (sp-32+(i:Int))=_
  unfold save
  rw [if_pos (by omega)]
  have offset : (sp-32+i-(sp-32)).toNat=i := by omega
  rw [offset]
  have lane : 11-i/8=r := by unfold i;omega
  have part : i%8=j := by unfold i;omega
  dsimp only; rw [lane,part]

private theorem readPreserved (h : CrcCopy.Mem) (sp src : Int) (n : Nat) (d : Nat → Word)
    (privateStack : src+n≤sp-32 ∨ sp≤src) :
    CrcCopyResult.bytes (save h sp d) src n=CrcCopyResult.bytes h src n := by
  unfold CrcCopyResult.bytes
  apply List.map_congr_left
  intro i member
  have bound := List.mem_range.mp member
  apply privateSave
  unfold CrcCopy.outside; omega

/-- The helper returns the decoded X0 for all short sizes and leaves the
    original caller memory visible outside the physical save area. -/
theorem shortCall (orig : CrcCopy.Mem) (src sp : Int) (n : Nat) (d : Nat → Word)
    (privateStack : src+n≤sp-32 ∨ sp≤src) (short : n<16) :
    let mem := save orig sp d
    let result := (shortResult n).eval (values (CrcCopyResult.bytes mem src n))
    CrcCopyResult.Run orig src none n (sp-32) 32 result mem ∧
    result = CrcCopyResult.checksum (CrcCopyResult.bytes orig src n) ∧
    CrcCopyResult.saved orig mem (sp-32) 32 := by
  have length : (CrcCopyResult.bytes orig src n).length=n := by simp [CrcCopyResult.bytes]
  dsimp only
  rw [readPreserved _ _ _ _ _ privateStack,shortRows ⟨n,short⟩]
  have val : (CrcEdgeRegs.observed .short n).eval (values (CrcCopyResult.bytes orig src n)) =
      CrcCopyResult.shortReg (CrcCopyResult.bytes orig src n) := by
    simp [CrcCopyResult.shortReg,CrcEdgeRegs.register,values,length]
  rw [val]
  have ran := CrcCopyResult.Run.shortRead (orig:=orig) (src:=src) (dest:=none) rfl (save orig sp d)
    (privateSave orig sp d) short
  exact ⟨ran,(CrcCopyResult.returned ran (by omega) (by simp)).1,privateSave orig sp d⟩

/-- At PC 675 all registers observed by the direct vector route come from
    the scalar initializer. The same 32-byte private save area covers both
    scalar and SIMD execution. The transfer uses the physical input bytes. -/
theorem fromCall (orig : CrcCopy.Mem) (src sp : Int) (n : Nat) (d : Nat → Word) (other : Regs)
    (privateStack : src+n≤sp-32 ∨ sp≤src) (mapped : 0≤src ∧ src+n<2^64) (small : n<120) :
    let mem := save orig sp d
    ∃ ret, CrcCopyResult.Run orig src none n (sp-32) 32 ret mem ∧
           ret=CrcCopyResult.checksum (CrcCopyResult.bytes orig src n) ∧
           CrcCopyResult.saved orig mem (sp-32) 32 := by
  by_cases short : n<16
  · exact ⟨_,shortCall orig src sp n d privateStack short⟩
  let pre := (CrcCopyResult.bytes (save orig sp d) src n).take (CrcCopyResult.head n)
  let address : Word := BitVec.ofFin ⟨src.toNat,by omega⟩
  let v := vectorRegs other address n pre
  have cfg := vectorEntry other address n pre
  have same := readPreserved orig sp src n d privateStack
  have range : ∀ k : Fin 120, k.val-CrcCopyResult.head k.val<112 := by decide +kernel
  have shortVector := range ⟨n,small⟩
  have seed : remW (v.v 1)=CrcCopyResult.seed ((CrcCopyResult.bytes orig src n).take (CrcCopyResult.head n)) (n%16) := by
    have h := cfg.2; simpa only [v,pre,same] using h
  obtain ⟨_,_,_,_,ran⟩ := CrcReadLaneTail.shortVectorCall orig src n (sp-32) 32 (save orig sp d)
    (privateSave orig sp d) (by omega) (by omega) v none cfg.1 seed shortVector
  exact ⟨_,ran,(CrcCopyResult.returned ran (by omega) (by simp)).1,privateSave orig sp d⟩

#print axioms fromCall
open Lean in
run_cmd do
  for th in #[``stackLayout,``cursor,``vectorEntry,``restoreByte,``shortCall,``fromCall] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected CRC initializer axiom {ax}"
end Norito.Release.CrcReadEntry
