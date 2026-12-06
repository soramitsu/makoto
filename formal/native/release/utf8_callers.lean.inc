import Utf8Complete
namespace Norito.Release.Utf8Callers
open Norito.Release.Utf8Complete Norito.Release.Utf8Dispatch MakotoPkg.m_simdutf8
abbrev W := BitVec 64
noncomputable section
open Classical

def readerRows : Array Nat := #READ_ROWS
def writerRows : Array Nat := #WRITE_ROWS
def readRow (l : Fin 3) (present : Bool) (order : Fin 3) (valid : Bool) :=
  readerRows[(((l.val*2+present.toNat)*3+order.val)*2+valid.toNat)]!
def writeRow (l : Fin 3) (put valid : Bool) := writerRows[(l.val*2+put.toNat)*2+valid.toNat]!

theorem readerCases : ∀ (l : Fin 3) (p : Bool) (o : Fin 3) (v : Bool),
    readRow l p o v = (if p && decide (o.val<2) then if v then 31 else 3 else 2) := by decide +kernel
theorem writerCases : ∀ (l : Fin 3) (p v : Bool),
    writeRow l p v = (if v then if p then 15 else 3 else 1) := by decide +kernel

def order (count remaining : W) : Fin 3 :=
  if count<remaining then 0 else if count=remaining then 1 else 2

theorem comparison (n r : W) : (order n r).val < 2 ↔ n≤r := by
  unfold order
  by_cases lt : n<r
  · simp [lt];exact BitVec.le_of_lt lt
  by_cases eq : n=r
  · simp [eq]
  · simp [lt,eq]
    have ne : n.toNat≠r.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    change ¬n.toNat<r.toNat at lt
    change r.toNat<n.toNat
    omega

def spanReply (start finish_ : W) : BitVec 192 := (1 : W) ++ start ++ finish_
def readReply (row : Nat) (start finish_ : W) : BitVec 192 :=
  (if row.testBit 2 then (1 : W) else 0) ++ (if row.testBit 3 then start else 0) ++
    (if row.testBit 4 then finish_ else 0)
def writeReply (row : Nat) (cursor : W) : BitVec 128 :=
  (if row.testBit 2 then (1 : W) else 0) ++ (if row.testBit 3 then cursor else 0)

private theorem exactly (heap : Nat → BitVec 8) (base cap p e : W) (v : Bool)
    (executed : Run (memory heap base cap) p.toNat e.toNat v) :
    v=true ↔ sf_accepts (Utf8Pack.source (memory heap base cap)) p.toNat e.toNat :=
  Utf8Dispatch.returned executed (sourceLanguage _)

/-- The prefix helper returns its tag, field start, and declared length. The reader
    passes precisely the bounded field to the physical validator and writes its full Option. -/
theorem readPhysical (heap : Nat → BitVec 8) (base cap outerEnd start count : W)
    (layout : Fin 3) (prefixOK v : Bool) (prefixBound : prefixOK=true → start≤outerEnd)
    (exec : prefixOK=true → count≤outerEnd-start →
      Run (memory heap base cap) start.toNat (start+count).toNat v) :
    let row := readRow layout prefixOK (order count (outerEnd-start)) v
    let field := prefixOK=true ∧ count≤outerEnd-start
    let accepted := sf_accepts (Utf8Pack.source (memory heap base cap)) start.toNat (start+count).toNat
    row.testBit 1 = true ∧ (row.testBit 0 = true ↔ field) ∧
      (field → (start+count).toNat=start.toNat+count.toNat ∧ (start+count)≤outerEnd) ∧
      readReply row start (start+count) = (if field ∧ accepted then spanReply start (start+count) else 0) := by
  dsimp only
  rw [readerCases]
  by_cases eligible : prefixOK=true ∧ count≤outerEnd-start
  · have checked := exactly _ _ _ _ _ v (exec eligible.1 eligible.2)
    have bound := prefixBound eligible.1
    have width := BitVec.toNat_sub_of_le bound
    have le := eligible.2
    change count.toNat≤(outerEnd-start).toNat at le
    have max := outerEnd.isLt
    have nw : start.toNat+count.toNat<2^64 := by omega
    have sum : (start+count).toNat = start.toNat+count.toNat := BitVec.toNat_add_of_lt nw
    have endBound : start+count≤outerEnd := by
      change (start+count).toNat≤outerEnd.toNat
      rw [sum]
      rw [width] at le
      change start.toNat≤outerEnd.toNat at bound
      omega
    have ord := (comparison _ _).mpr eligible.2
    cases v <;> simp_all [readReply,spanReply,Nat.testBit]
  · have fail : ¬ (prefixOK && decide ((order count (outerEnd-start)).val<2))=true := by
      simp [comparison,eligible]
    simp [fail,eligible,readReply,Nat.testBit]

/-- The writer always checks the whole input slice. Only a positive return reaches
    put_span, whose returned cursor and caller-visible memory are forwarded. -/
theorem writePhysical (heap putAfter : Nat → BitVec 8) (base cap cursor : W)
    (layout : Fin 3) (putOK valid : Bool)
    (exec : Run (memory heap base cap) 0 cap.toNat valid) :
    let row := writeRow layout putOK valid
    let accepted := sf_accepts (Utf8Pack.source (memory heap base cap)) 0 cap.toNat
    row.testBit 0=true ∧ (row.testBit 1=true ↔ accepted) ∧
      writeReply row cursor = (if accepted ∧ putOK=true then (1 : W) ++ cursor else 0) ∧
      (if row.testBit 1 then putAfter else heap) = (if accepted then putAfter else heap) := by
  dsimp only
  rw [writerCases]
  have checked := exactly heap base cap 0 cap valid exec
  cases valid <;> cases putOK <;> simp_all [writeReply,Nat.testBit]

end
end Norito.Release.Utf8Callers

#print axioms Norito.Release.Utf8Callers.readPhysical
#print axioms Norito.Release.Utf8Callers.writePhysical
open Lean in
run_cmd do
  let allowed := ← collectAxioms `Norito.Release.Utf8Complete.validator
  for theoremName in #[`Norito.Release.Utf8Callers.readPhysical,`Norito.Release.Utf8Callers.writePhysical] do
    for ax in ← collectAxioms theoremName do
      unless allowed.contains ax do throwError "unexpected UTF-8 string caller dependency {ax}"
