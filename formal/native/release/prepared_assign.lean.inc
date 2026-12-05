import PreparedFrame
import TextAssignResult

namespace Norito.Release.PreparedAssign
open SpanHeap

def inputBase (heap : Heap) (desc : W) := TextAssignResult.word heap desc.toNat
def inputSize (heap : Heap) (desc : W) := TextAssignResult.word heap (desc.toNat + 8)

def apart (a : W) (n : Nat) (b : W) (m : Nat) :=
  a.toNat+n ≤ b.toNat ∨ b.toNat+m ≤ a.toNat

def assignmentABI (h : Heap) (desc dst : W) :=
  let s := inputBase h desc
  let n := inputSize h desc
  desc.toNat+16≤2^64 ∧ s.toNat+n.toNat≤2^64 ∧ dst.toNat+65544≤2^64 ∧
    apart s n.toNat dst 65544 ∧ apart desc 16 dst 65544

def validInput (h : Heap) (desc : W) :=
  let n := inputSize h desc
  let input := view h (inputBase h desc) n
  n.toNat ≤ 65535 ∧ MakotoPkg.m_simdutf8.sf_accepts input 0 (Makoto.Seq.len input)

def originalData (h : Heap) (desc : W) : List Byte :=
  let n := (inputSize h desc).toNat
  let w := SpanPrefix.groups n
  List.ofFn fun i : Fin (w+n) =>
    if i.val < w then BitVec.ofNat 8 (SpanPrefix.digit true n i.val)
    else h ((inputBase h desc).toNat+(i.val-w))

def requiredSize (q : PreparedFrame.Request) (n : W) :=
  (EncoderStart.cursor 1 q.alignment).toNat + SpanPrefix.groups n.toNat + n.toNat

def fits (q : PreparedFrame.Request) (n : W) : Prop :=
  EncoderStart.cursor 1 q.alignment ≠ 0 ∧ requiredSize q n ≤ q.cap.toNat

instance (q : PreparedFrame.Request) (n : W) : Decidable (fits q n) := by unfold fits; infer_instance

def originalWire (q : PreparedFrame.Request) (h : Heap) (desc : W) :=
  let p := (EncoderStart.cursor 1 q.alignment).toNat
  let n := requiredSize q (inputSize h desc)
  let xs := PreparedFrame.bytes (PreparedSeal.address h) q.dst q.cap
  FrameSuccess.completed (xs.take p) (originalData h desc) (xs.drop n)
    (PreparedFrame.bytes (PreparedSeal.address h) q.schema 16) .v_Compact (BitVec.ofNat 64 (n-p))

theorem assigned (h : Heap) (desc dst : W) (abi : assignmentABI h desc dst) :
    let s := inputBase h desc
    let n := inputSize h desc
    (∃ ok after, TextAssignResult.Execution h s dst n ok after) ∧
    ∀ ok after, TextAssignResult.Execution h s dst n ok after →
      (ok=true ↔ validInput h desc) ∧ (ok=false → after=h) ∧
      (ok=true → TextWriter.usedWord after dst=n ∧
        ∀ i<n.toNat, after (dst.toNat+i) = h (s.toNat+i)) := by
  obtain ⟨existsRun,post⟩ := TextAssignResult.verified h desc dst abi
  refine ⟨existsRun,?_⟩
  intro ok after run
  obtain ⟨_,rejected,_⟩ := post ok after run
  obtain ⟨decision,effect⟩ := TextAssignResult.effects _ _ _ _ _ _ run
  refine ⟨decision,rejected,?_⟩
  intro yes
  simp only [yes,if_true] at effect
  subst after
  let s := inputBase h desc
  let n := inputSize h desc
  have small : n.toNat≤65535 := (decision.mp yes).1
  refine ⟨TextAssignResult.readStore ..,?_⟩
  intro i lt
  change i<n.toNat at lt
  change TextAssignResult.written h s dst n (dst.toNat+i) = h (s.toNat+i)
  simp [TextAssignResult.written,TextAssignResult.store,put,
    show ¬65536≤i by omega,lt]

theorem accepted (h : Heap) (desc dst : W) (abi : assignmentABI h desc dst) :
    (∃ after, TextAssignResult.Execution h (inputBase h desc) dst (inputSize h desc) true after) ↔ validInput h desc := by
  obtain ⟨existsRun,post⟩ := assigned h desc dst abi
  constructor
  · rintro ⟨after,run⟩
    exact (post true after run).1.mp rfl
  · intro valid
    obtain ⟨ok,after,run⟩ := existsRun
    have yes := (post ok after run).1.mpr valid
    exact ⟨after,yes ▸ run⟩

theorem originalPayload (q : PreparedFrame.Request) (h after : Heap) (desc : W)
    (abi : assignmentABI h desc q.src)
    (run : TextAssignResult.Execution h (inputBase h desc) q.src (inputSize h desc) true after) :
    TextWriter.usedWord after q.src = inputSize h desc ∧ PreparedFrame.sourceData q after = originalData h desc := by
  obtain ⟨_,_,yes⟩ := (assigned h desc q.src abi).2 true after run
  obtain ⟨used,copied⟩ := yes rfl
  refine ⟨used,?_⟩
  unfold PreparedFrame.sourceData originalData
  dsimp only
  rw [used]
  congr 1
  funext i
  split
  · rfl
  · apply copied; omega

theorem preservedSlice (q : PreparedFrame.Request) (h after : Heap) (desc base cap : W)
    (abi : assignmentABI h desc q.src)
    (run : TextAssignResult.Execution h (inputBase h desc) q.src (inputSize h desc) true after)
    (mapped : base.toNat+cap.toNat<2^64) (disjoint : apart base cap.toNat q.src 65544) :
    PreparedFrame.bytes (PreparedSeal.address after) base cap = PreparedFrame.bytes (PreparedSeal.address h) base cap := by
  have small := ((assigned h desc q.src abi).2 true after run).1.mp rfl |>.1
  obtain ⟨_,_,same⟩ := (TextAssignResult.verified h desc q.src abi).2 true after run
  unfold PreparedFrame.bytes
  congr 1
  funext i
  have bound : base.toNat+i.val<2^64 := by have := i.isLt; omega
  simp only [PreparedSeal.address,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i.val<2^64 by omega),Nat.mod_eq_of_lt bound]
  apply same
  change (inputSize h desc).toNat ≤ 65535 at small
  unfold apart at disjoint
  change ¬(_ ∧ _ < q.src.toNat+(inputSize h desc).toNat) ∧ _
  have := i.isLt
  omega

/-- The cursor, return registers and caller heap measured against the slice before assignment. -/
def observation (q : PreparedFrame.Request) (h after : Heap) (desc : W)
    (helper : PreparedFrame.Mem → W × PreparedFrame.Mem) : Prop :=
    let first := EncoderStart.initialized .v_Compact 1 q.alignment
    let p := EncoderStart.cursor 1 q.alignment
    let r := PreparedFrame.payload q after
    let bits := EncoderText.row first r.ok
    let state := EncoderText.writer first bits r.next.toNat
    let written := if EncoderText.called bits then r.after else after
    let n := PreparedSeal.nextCursor bits p r.next
    let ok := fits q (inputSize h desc)
    let expected := BitVec.ofNat 64 (requiredSize q (inputSize h desc))
    (ok → PreparedFrame.dataBytes q after = originalData h desc) ∧
    ∃ e, SealDispatch.execute SealDispatch.raw ⟨EncoderSealResult.tag state.f_layout,state.f_failed,
          state.f_compact_length,EncoderSealResult.noField 18446744073709551615⟩ 30 SealDispatch.base {}=some e ∧
      let result := EncoderSealResult.finish q.dst q.cap 16 n q.alignment (PreparedSeal.address written)
        (PreparedFrame.frameHeap (PreparedFrame.args q after) .v_Compact helper) e
      (result.present,result.size) = (if ok then (1,expected) else (0,0)) ∧
      PreparedSeal.sourceReturn (PreparedSeal.sealOption result.present result.size) = (if ok then expected else 0) ∧
      (if ok then (∀ j, j.toNat < q.cap.toNat → result.heap (q.dst+j) =
             FrameSuccess.view (originalWire q h desc) (PreparedFrame.relative (PreparedSeal.address after) q.dst) j) ∧
           (∀ addr, q.cap.toNat≤(addr-q.dst).toNat → result.heap addr=PreparedSeal.address after addr)
       else result.heap=PreparedSeal.address after)

theorem admission (q : PreparedFrame.Request) (h after : Heap) (desc : W)
    (abi : assignmentABI h desc q.src)
    (run : TextAssignResult.Execution h (inputBase h desc) q.src (inputSize h desc) true after) :
    PreparedFrame.admitted q after ↔ fits q (inputSize h desc) := by
  have used := (originalPayload q h after desc abi run).1
  have small := (((assigned h desc q.src abi).2 true after run).1.mp rfl).1
  simp only [PreparedFrame.admitted,PreparedFrame.frameSize,fits,requiredSize,used,small,true_and]

/-- The entire compact frame, including the CRC input, comes from the pre-assignment
    caller bytes. A failed encoder returns the unchanged post-assignment heap. -/
theorem encoded (q : PreparedFrame.Request) (h after : Heap) (desc : W)
    (helper : PreparedFrame.Mem → W × PreparedFrame.Mem)
    (abi : assignmentABI h desc q.src)
    (run : TextAssignResult.Execution h (inputBase h desc) q.src (inputSize h desc) true after)
    (mapped : q.dst.toNat+q.cap.toNat<2^64 ∧ q.src.toNat+65544<2^64)
    (separate : apart q.dst q.cap.toNat q.src 65544)
    (schemaSeparate : apart q.schema 16 q.src 65544)
    (schemaLoan : PreparedSeal.ready q.dst q.cap q.schema 16)
    (crc : fits q (inputSize h desc) → PreparedFrame.traced q after helper) :
    observation q h after desc helper := by
  unfold observation
  dsimp only
  have ⟨used,input⟩ := originalPayload q h after desc abi run
  have size : PreparedFrame.frameSize q after = requiredSize q (inputSize h desc) := by
    unfold PreparedFrame.frameSize requiredSize; rw [used]
  have decision := admission q h after desc abi run
  have sep : q.src.toNat+65544≤q.dst.toNat ∨ q.dst.toNat+q.cap.toNat≤q.src.toNat := Or.symm separate
  refine ⟨fun ok => (PreparedFrame.crcInput q after mapped sep (decision.mpr ok)).trans input,?_⟩
  obtain ⟨e,exit,regs,ret,mem⟩ := PreparedFrame.outcome q after helper mapped sep schemaLoan (fun ok => crc (decision.mp ok))
  refine ⟨e,exit,?_,?_,?_⟩
  · simpa only [decision,size] using regs
  · simpa only [decision,size] using ret
  · by_cases ok : fits q (inputSize h desc)
    · rw [if_pos ok]
      rw [if_pos (decision.mpr ok)] at mem
      obtain ⟨wire,unchanged⟩ := mem
      refine ⟨?_,unchanged⟩
      intro j _
      rw [wire]
      have schemaBound : q.schema.toNat+16<2^64 := by
        have ready := schemaLoan
        simp only [PreparedSeal.ready,SealWriterRefusal.valid,Bool.and_eq_true,decide_eq_true_eq] at ready
        have bound := ready.1.1.2
        change q.schema.toNat ≤ 18446744073709551599 at bound; omega
      have sch := preservedSlice q h after desc q.schema 16 abi run schemaBound schemaSeparate
      have dst := preservedSlice q h after desc q.dst q.cap abi run mapped.1 separate
      unfold PreparedFrame.sourceWire originalWire
      simp only [input,size,sch,dst]
    · rw [if_neg ok]
      rwa [if_neg (fun yes => ok (decision.mp yes))] at mem

#print axioms encoded
open Lean in
run_cmd do
  let frame ← collectAxioms ``PreparedFrame.outcome
  let assigned ← collectAxioms ``TextAssignResult.verified
  for ax in ← collectAxioms ``encoded do
    unless frame.contains ax || assigned.contains ax do throwError "unexpected composed encoder axiom {ax}"
end Norito.Release.PreparedAssign
