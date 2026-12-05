import CrcReadObservations

namespace Norito.Release.CrcFullRead
open Makoto.Crc64 Makoto.Crc64Fold
open CrcLaneDecode (remW)
open CrcReadLaneTail (Regs Count)
open CrcCopy (Mem)
abbrev Byte := BitVec 8

def readBytes (h : Mem) (src : Word) (n : Nat) := CrcCopyResult.bytes h src.toNat n

/-- The scalar prologue seeds Q1 from the bytes already read and sets X10 and X11. -/
def vectorInput (m : Mem) (ptr : Word) (n : Nat) (regs : Regs) :=
  CrcReadEntry.vectorRegs regs ptr n ((readBytes m ptr n).take (CrcCopyResult.head n))

def pending (m : Mem) (src : Word) (n : Nat) := (readBytes m src n).drop (CrcCopyResult.head n)

def finalRegs (s : Regs) := ((CrcReadSchedule.raw 961).get!).foldlM Norito.Crc64Machine.finalStep s

def laneByte (regs : Regs) (r j : Nat) := (regs.v r).extractLsb' (8*j) 8

/-- A common execution starts with the scalar registers and follows the selected
    vector count and data transitions to the X8, X10 and X11 used by the scalar suffix. -/
inductive Execution (orig : Mem) (src : Word) (n : Nat) (sp : Int) (lr : Word)
    (d : Nat → Word) (regs : Regs) : Word → Prop
  | short (small : n<16) :
      Execution orig src n sp lr d regs ((CrcReadEntry.shortResult n).eval
        (CrcReadEntry.values (readBytes (CrcReadEntry.save orig sp d) src n)))
  | vector (large : 16≤n) (w : Regs) (rest : List Byte) (t : Count)
      (trace : CrcReadWide.Trace 675 ⟨0,(pending (CrcReadEntry.save orig sp d) src n).length,none⟩
        (vectorInput (CrcReadEntry.save orig sp d) src n regs)
        (pending (CrcReadEntry.save orig sp d) src n) w rest)
      (edge : CrcReadWide.EndsAt trace t)
      (endRegs : Regs) (reduced : finalRegs w=some endRegs)
      (reads : List Int) (returned : CrcReadSuffix.Returned)
      (suffix : CrcReadSuffix.Run (CrcReadEntry.save orig sp d) (laneByte endRegs) 973
        ⟨endRegs.x 8,(((vectorInput (CrcReadEntry.save orig sp d) src n regs).x 10).toNat:Int)+t.ptr,
          t.left,sp-32,lr⟩ reads returned) :
      Execution orig src n sp lr d regs returned.x0

private theorem originalBytes (orig : Mem) (src : Word) (n : Nat) (sp : Int) (d : Nat → Word)
    (privateStack : (src.toNat:Int)+n≤sp-32 ∨ sp≤(src.toNat:Int)) :
    readBytes (CrcReadEntry.save orig sp d) src n = readBytes orig src n := by
  unfold readBytes CrcCopyResult.bytes
  apply List.map_congr_left
  intro i member
  have bound := List.mem_range.mp member
  apply CrcReadEntry.privateSave
  unfold CrcCopy.outside
  omega

theorem fromCall (orig : Mem) (src : Word) (n : Nat) (sp : Int) (lr : Word) (d : Nat → Word) (regs : Regs)
    (mapped : src.toNat+n<2^64) (privateStack : (src.toNat:Int)+n≤sp-32 ∨ sp≤(src.toNat:Int)) :
    ∃ ret, Execution orig src n sp lr d regs ret ∧
      CrcCopyResult.Run orig src.toNat none n (sp-32) 32 ret (CrcReadEntry.save orig sp d) ∧
      ret = CrcCopyResult.checksum (readBytes orig src n) := by
  by_cases short : n<16
  · obtain ⟨ran,val,_⟩ := CrcReadEntry.shortCall orig src.toNat sp n d privateStack short
    exact ⟨_,.short short,ran,val⟩
  let m := CrcReadEntry.save orig sp d
  let head := CrcCopyResult.head n
  let v := vectorInput m src n regs
  let bs := pending m src n
  have large : 16≤n := by omega
  have hp : head≤n := by
    unfold head CrcCopyResult.head CrcEdgeRegs.size
    split <;> omega
  have len : bs.length=n-head := by simp [bs,pending,readBytes,CrcCopyResult.bytes,head]
  have config := CrcReadEntry.vectorEntry regs src n ((readBytes m src n).take head)
  have saved := CrcReadEntry.privateSave orig sp d
  have input := originalBytes orig src n sp d privateStack
  have seed : remW (v.v 1)=CrcCopyResult.seed ((readBytes orig src n).take head) (n%16) := by
    simpa only [v,vectorInput,←input] using config.2
  obtain ⟨w,rest,path,limit,ends,barrett,ran⟩ :=
    CrcReadWide.vectorCall orig src.toNat n (sp-32) 32 m saved (by omega) large (by omega) v none config.1 seed
  change CrcReadWide.Trace 675 ⟨0,bs.length,none⟩ v bs w rest at path
  change rest=bs.drop (bs.length-rest.length) at ends
  obtain ⟨count,endCount,pointer,remaining⟩ := CrcReadWide.entryCount path (by omega)
  have less : rest.length≤bs.length := by
    have e := congrArg List.length ends
    simp only [List.length_drop] at e; omega
  let consumed := head+count.ptr
  have total : consumed+count.left=n := by dsimp only [consumed]; omega
  have original : rest=(readBytes orig src n).drop consumed := by
    rw [ends]
    unfold bs pending
    rw [List.drop_drop]
    change (readBytes m src n).drop _ = _
    rw [show readBytes m src n=readBytes orig src n from input]
    congr 1
    simp only [List.length_drop,readBytes,CrcCopyResult.bytes,List.length_map,List.length_range]
    dsimp only [consumed,head] at *
    omega
  have regResult : ∃ endRegs, finalRegs w=some endRegs ∧ endRegs.x 8=remW (w.v 1) := by
    change (finalRegs w).map (fun post => post.x 8) = some _ at barrett
    cases e : finalRegs w with
    | none => simp [e] at barrett
    | some endRegs => exact ⟨endRegs,rfl,by simpa only [e,Option.map_some,Option.some.injEq] using barrett⟩
  obtain ⟨endRegs,reduced,acc⟩ := regResult
  let x8 := remW (w.v 1)
  obtain ⟨suffix,x0,_⟩ := CrcReadSuffix.fromWindow orig src.toNat sp n consumed x8 lr
    d (laneByte endRegs) (by omega) (by omega) privateStack
  have countEq : n-consumed=count.left := by omega
  have cursor := (CrcReadEntry.cursor regs src n ((readBytes m src n).take head) large mapped).1
  change (v.x 10).toNat=src.toNat+head at cursor
  have ptrEq : ((v.x 10).toNat:Int)+count.ptr=(src.toNat:Int)+consumed := by
    dsimp only [consumed]; omega
  let returned := CrcReadSuffix.returned m (CrcReadSuffix.finished m
    ⟨x8,(src.toNat:Int)+consumed,n-consumed,sp-32,lr⟩) (laneByte endRegs)
  have returnWord : returned.x0=CrcCopyResult.tailReg rest x8 := by
    rw [original]; exact x0
  have rel : CrcCopyResult.Run orig src.toNat none n (sp-32) 32 returned.x0 m := by
    rw [returnWord]; exact ran
  refine ⟨returned.x0,Execution.vector large w rest count path endCount endRegs reduced
    (CrcReadSuffix.addresses ((src.toNat:Int)+consumed) count.left) returned ?_,
    rel,(CrcCopyResult.returned rel (by omega) (by simp)).1⟩
  change CrcReadSuffix.Run m (laneByte endRegs) 973 ⟨endRegs.x 8,_,count.left,sp-32,lr⟩
    (CrcReadSuffix.addresses ((src.toNat:Int)+consumed) count.left) returned
  rw [←countEq,ptrEq,acc]
  exact suffix

/-- Every signed-image execution on the given input returns the reference CRC.
    The execution relation itself has only instruction, control and register premises. -/
theorem value {orig src n sp lr d regs ret} (run : Execution orig src n sp lr d regs ret)
    (mapped : src.toNat+n<2^64) (privateStack : (src.toNat:Int)+n≤sp-32 ∨ sp≤(src.toNat:Int)) :
    ret=CrcCopyResult.checksum (readBytes orig src n) := by
  cases run with
  | short small => exact (CrcReadEntry.shortCall orig src.toNat sp n d privateStack small).2.1
  | vector large w rest t trace edge endRegs reduced actualReads out suffix =>
    let m := CrcReadEntry.save orig sp d
    let bs := pending m src n
    let v := vectorInput m src n regs
    let head := CrcCopyResult.head n
    have headFits : head≤n := by unfold head CrcCopyResult.head CrcEdgeRegs.size; split <;> omega
    have len : bs.length=n-head := by simp [bs,pending,readBytes,CrcCopyResult.bytes,head]
    have seed := (CrcReadEntry.vectorEntry regs src n ((readBytes m src n).take head)).2
    change CrcReadWide.Trace 675 ⟨0,bs.length,none⟩ v bs w rest at trace
    have room : bs.length<2^64 := by omega
    obtain ⟨ptr,left,small⟩ := CrcReadWide.allEntryCounts trace room t edge
    have ends := (CrcReadObservations.anyRead trace).2.1
    have less : rest.length≤bs.length := by
      have eq := congrArg List.length ends
      simp only [List.length_drop] at eq; omega
    let consumed := head+t.ptr
    have within : consumed≤n := by dsimp only [consumed]; omega
    have countEq : n-consumed=t.left := by dsimp only [consumed]; omega
    have original : rest=(readBytes orig src n).drop consumed := by
      calc
        rest = bs.drop (bs.length-rest.length) := ends
        _ = (readBytes m src n).drop consumed := by
          change ((readBytes m src n).drop head).drop (bs.length-rest.length) = _
          rw [List.drop_drop,←ptr]
        _ = (readBytes orig src n).drop consumed := by rw [show readBytes m src n=readBytes orig src n from originalBytes _ _ _ _ _ privateStack]
    have final := CrcReadWide.finalX8 trace
    change (finalRegs w).map (fun post => post.x 8)=some (remW (w.v 1)) at final
    rw [reduced] at final
    have acc : endRegs.x 8=remW (w.v 1) := Option.some.inj final
    have cursor := (CrcReadEntry.cursor regs src n ((readBytes m src n).take head) large mapped).1
    change (v.x 10).toNat=src.toNat+head at cursor
    have ptrEq : ((v.x 10).toNat:Int)+t.ptr=(src.toNat:Int)+consumed := by dsimp only [consumed]; omega
    obtain ⟨window,x0,_⟩ := CrcReadSuffix.fromWindow orig src.toNat sp n consumed (endRegs.x 8) lr
      d (laneByte endRegs) within (by omega) privateStack
    change CrcReadSuffix.Run m (laneByte endRegs) 973 ⟨_,((v.x 10).toNat:Int)+t.ptr,t.left,sp-32,lr⟩ actualReads out at suffix
    rw [ptrEq,←countEq] at suffix
    have returnEq := (CrcReadSuffix.deterministic suffix window).2
    change out.x0=_
    rw [returnEq,x0]
    change CrcCopyResult.tailReg ((readBytes orig src n).drop consumed) (endRegs.x 8) = _
    rw [←original,acc]
    have bytesLen : (readBytes m src n).length=n := by simp [readBytes,CrcCopyResult.bytes]
    have result := CrcReadObservations.checksum bytesLen large (by omega) seed trace
    exact result.trans (congrArg CrcCopyResult.checksum (originalBytes orig src n sp d privateStack))

theorem refines {orig src n sp lr d regs ret} (execution : Execution orig src n sp lr d regs ret)
    (mapped : src.toNat+n<2^64) (privateStack : (src.toNat:Int)+n≤sp-32 ∨ sp≤(src.toNat:Int)) :
    CrcCopyResult.Run orig src.toNat none n (sp-32) 32 ret (CrcReadEntry.save orig sp d) := by
  obtain ⟨actual,_,normal,eq⟩ := fromCall orig src n sp lr d regs mapped privateStack
  rw [(value execution mapped privateStack).trans eq.symm]
  exact normal

#print axioms fromCall
#print axioms refines
open Lean in
run_cmd do
  for th in [``fromCall,``refines] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected hardware CRC axiom {ax}"
end Norito.Release.CrcFullRead
