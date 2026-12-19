import LinkedStart
import LinkedSeries

/-!
Connect the captured vector layout to every reached adapter handoff,
the word-indexed batch, the decoded tests and the success or assertion
exit. The operating system, allocation validity and assertion handler
are outside this sequential model.
-/
namespace NiuePay.A64.Residual.Transfer
open NiuePay.Batch Bytes Stores Driver
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def clear (base : Word) (addr size : Nat) :=
  addr + size ≤ base.toNat ∨ base.toNat + 176 ≤ addr

structure Ready (x : Regs) (m : Memory) (h : Word) (b : Bases) (data : Data) : Prop
    extends Input x m h where
  valid : Adapter.Layout m (start x) h 1000000 b data
  header : clear (start x) h.toNat 192
  source : ∀ c, c < 8 → clear (start x) (b c).toNat (1000000 * stride c)
  resultFit : (x 8).toNat + 96 ≤ 2^64
  resultAligned : (x 8).toNat % 8 = 0
  resultApart : Separate (x 8) ((start x).toNat - 704) 880

variable {x : Regs} {m : Memory} {h : Word} {b : Bases} {data : Data}

theorem layout (ready : Ready x m h b data) :
    Adapter.Layout (init x m h) ((started x h) 31) ((started x h) 20) 1000000 b data := by
  change Adapter.Layout (init x m h) (start x) h 1000000 b data
  have f := ready.valid
  have frame := (initialized ready.toInput).2.2.2
  have same (j : Nat) (small : j < 192) :
      init x m h (Adapter.offset h j) = m (Adapter.offset h j) := by
    apply frame
    have size := f.headerFit
    have sep := ready.header
    unfold clear at sep
    unfold external Adapter.offset
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨f.room, f.aligned, f.headerFit, f.headerAligned, f.headerApart, ?_, ?_, ?_, f.columns⟩
  · intro c hc i hi
    rw [same _ (by omega), f.pointers c hc i hi]
  · intro c hc i hi
    rw [same _ (by omega), f.lengths c hc i hi]
  · apply Bytes.stable f.source
    intro c hc q lo hi
    apply frame
    have sep := ready.source c hc
    change q.toNat < (b c).toNat + 1000000 * stride c at hi
    unfold external
    unfold clear at sep
    omega

def calls (x : Regs) (m : Memory) (h : Word) (b : Bases) (data : Data) (slide : Word) :=
  Adapter.supply (started x h) (init x m h) b data slide

theorem frames (ready : Ready x m h b data) (slide : Word) (i : Nat) (small : i < 16) :
    Saved (calls x m h b data slide (blockStart i) (blockEnd i)).mem (start x) x := by
  intro j hj k hk
  have spanEq := (span ready.toInput).1
  have addr : (Stores.address (start x) (16+j) k).toNat =
      (start x).toNat + 8*(16+j)+k := by
    unfold Stores.address slotAddress
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8*(16+j) < 2^64 by omega),
      Nat.mod_eq_of_lt (show (start x).toNat + 8*(16+j) < 2^64 by omega),
      Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  have same := Adapter.framed (layout ready) slide i small
  unfold calls
  rw [same, (initialized ready.toInput).2.1 j hj k hk]
  change (start x).toNat ≤ _
  omega

structure Delivered (last : Memory) (x : Regs) (t : Totals) : Prop where
  status : ∃ out r, copy last (start x) (x 8) = some out ∧ Framed (x 8) last out ∧
    readTotals out (x 8) = some (tuple t) ∧ finish out (start x) = some r ∧
    r.sp = x 31 ∧ r.pc = x 30 ∧ ∀ i, i < 6 → r.x (savedReg i) = some (x (savedReg i))

theorem returned (ready : Ready x m h b data) {last : Memory} {t : Totals}
    (record : RecordAt last (start x) t) (kept : Saved last (start x) x) :
    Delivered last x t := by
  obtain ⟨out, copied, frame, _, bytes⟩ := output record ready.resultFit ready.resultAligned
  obtain ⟨eq, _, low⟩ := span ready.toInput
  have apart := ready.resultApart
  have sep : Separate (x 8) ((start x).toNat + 128) 48 := by
    unfold Separate at *
    omega
  obtain ⟨r, done, sp, pc, regs⟩ := restore (saved kept (by omega) sep frame)
  refine ⟨out,r,copied,frame,bytes,done,?_,pc,regs⟩
  rw [sp, start, BitVec.sub_add_cancel]

theorem endToEnd (p : Fetch.Program) (ready : Ready x m h b data) (slide : Word) :
    let r := reference blank data 1000000
    let inputs := window (calls x m h b data slide) data
    ∃ (entry : Begin), ∃ e last seen pc,
      begin x m = some entry ∧ entry.x 19 = x 8 ∧ entry.x 20 = h ∧
      drive (Fetch.invoke p) .timed inputs (entry.x 31) 65535 1000000 16 0 entry.mem =
        some (e,last) ∧
      Fetch.observed p inputs (entry.x 31) 16 0 entry.mem = some seen ∧
      (∀ scratch, Adapter.series p entry.x slide scratch 16 0 entry.mem = some (seen,last)) ∧
      CallerInput.A64.ClosureCalls.run Mach.closureWords CallerInput.A64.AdaptiveCaller.first
        CallerInput.A64.AdaptiveCaller.panic seen = some pc ∧
      Exact step blank (AdaptiveBatch.rows data 0 1000000) ⟨r.totals,e.index,e.code.toNat⟩ ∧
      RecordAt last (entry.x 31) r.totals ∧
      (if r.code = 0 then pc = 261 ∧ Delivered last x r.totals else pc = 278) := by
  have prep : ∀ i, i < 16 → Prepared (start x) 1000000 b data (blockStart i) (blockEnd i)
      (calls x m h b data slide (blockStart i) (blockEnd i)) :=
    Adapter.preparedAt (layout ready) slide
  have opening := (initialized ready.toInput).1
  obtain ⟨e,last,seen,ran,obs,checks,exactRows,ledger⟩ := Fetch.closure p opening prep
  have spanEq := (span ready.toInput).1
  have kept := preserved opening (by omega) prep (frames ready slide) ran
  have live (scratch : Word → Regs) :
      Adapter.series p (started x h) slide scratch 16 0 (init x m h) = some (seen,last) := by
    obtain ⟨seen', obs', walked⟩ := Adapter.traverse (p := p) (slide := slide)
      (layout ready) opening ran scratch
    change Fetch.observed p (window (calls x m h b data slide) data) (start x) 16 0 (init x m h) =
        some seen' at obs'
    rw [obs] at obs'
    cases obs'
    exact walked
  refine ⟨_,e,last,seen,_,measured ready.toInput,rfl,rfl,ran,obs,live,checks,exactRows,ledger,?_⟩
  split
  · exact ⟨rfl, returned ready ledger kept⟩
  · rfl

#print axioms layout
#print axioms frames
#print axioms returned
#print axioms endToEnd
end NiuePay.A64.Residual.Transfer
