import ClosureSequence

/-!
Compose the entry and return proofs with the call trace. The preconditions
describe one initial memory. No result, prefix length, initial accumulator,
per-call header or tuple contents appear in those preconditions.
-/
namespace NiuePay.A64.ClosureResult
open NiuePay.Batch ColumnMemory RecordMemory ClosureFrame ClosureMemory ClosureSequence
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

structure Code (image : List Nat) (first panic : Word) : Prop where
  prefixEq : image.take 14 = prefixWords
  calls : ClosureCalls.agrees image first panic = true
  suffixEq : (image.drop 261).take 17 = suffixWords

def Observed (image : List Nat) (first panic slide : Word) (x : Regs) (cols : Word)
    (b : Bases) (m last : Memory) (t : Totals) : Prop :=
  ∃ calls results,
    ClosureFrame.start (image.take 14) x m = some (prepared x m cols) ∧
    ClosureCalls.decode image first panic = some calls ∧ calls.length = 16 ∧
    calls.map ClosureCalls.Call.range = measuredRanges ∧
    Trace image first slide x cols b (sliceLengths 1000000)
      (startMem x m cols) calls results last ∧
    ClosureCalls.run image first panic results = some 261 ∧
    ClosureFrame.finish ((image.drop 261).take 17) (live x cols) last =
      some (returned x last t) ∧
    readTuple (output x last t) (x 8) = some t

variable {image : List Nat} {first panic : Word} {x : Regs} {m last : Memory}
  {cols : Word} {b : Bases} {rows : List Row} {n : Lengths}

/-- This statement concerns the public memory projection. The private
stack is excluded, including temporary assertion writes between calls. -/
theorem outside {calls results slide} (f : Frame x)
    (tr : Trace image first slide x cols b n m calls results last)
    (q : Word) (away : ¬(area x).contains q) : last q = m q := by
  induction tr with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih =>
    rw [ih, byteImage f.valid _ _ (.refl slots), if_neg]
    change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176) at away
    omega

def Success (image : List Nat) (first panic slide : Word) (x : Regs) (cols : Word)
    (b : Bases) (m : Memory) (rows : List Row) : Prop :=
  ∃ last final,
    Observed image first panic slide x cols b m last final ∧
    Count.Observed Count.Stored b (sliceLengths 1000000) (sp x) (batchSP x)
      (startMem x m cols) measuredRanges last ∧
    Represents (output x last final) (x 8) (tuple final) ∧
    (∀ q, ¬(space x).contains q → ¬(totalsArea (x 8)).contains q →
      output x last final q = m q) ∧
    Exact step blank rows ⟨final, 1000000, 0⟩ ∧
    Sums blank final (fun weight => (rows.map weight).sum) ∧
    NiuePay.Batch.wide final.ch final.cl + NiuePay.Batch.wide final.wh final.wl =
      NiuePay.Batch.wide final.sh final.sl

theorem million (code : Code image first panic) (slide : Word)
    (p : Private x cols b (sliceLengths 1000000))
    (capture : read64 m (x 0) = some cols)
    (h : Header m cols b (sliceLengths 1000000))
    (source : Backing m b (sliceLengths 1000000) rows)
    (valid : ∀ r ∈ rows, r.valid) :
    Success image first panic slide x cols b m rows := by
  obtain ⟨setup, empty⟩ := initial p.frame capture
  have hdr : Header (startMem x m cols) cols b (sliceLengths 1000000) :=
    h.keep p (outsideFrame p.frame)
  obtain ⟨last, t, calls, stores, read, _, exactRows, sums, conserved⟩ :=
    Count.storedMillion (backing p source) valid empty (separation p)
  obtain ⟨cs, decoded, size, plan, bound⟩ := bindings code.calls x cols slide
  obtain ⟨trace, _, stable⟩ :=
    execute p hdr empty (entry := startMem x m cols) (fun _ _ => rfl) bound plan calls
  have passes := (ClosureCalls.checked code.calls _).mpr
    (rfl : measuredRanges.map (fun (a,d) => (d-a, (0 : BitVec 8))) = _)
  obtain ⟨ret, bytes, rest⟩ := result p.frame stable read (live x cols) rfl rfl
  refine ⟨last, t, ⟨cs, _, ?_, decoded, size, plan, trace, passes, ?_,
    observe p.frame last t⟩, stores, bytes, ?_, exactRows, sums, conserved⟩
  · rw [code.prefixEq, setup]
  · rw [code.suffixEq, ret]
  · intro q away out
    have free : ¬(area x).contains q := by
      obtain ⟨a, e, i⟩ := splitStack p
      have top := (spBounds p.frame).1
      unfold Region.contains at away
      change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176)
      omega
    exact (rest q out).trans ((outside p.frame trace q free).trans (outsideFrame p.frame q free))

#print axioms outside
#print axioms million
end NiuePay.A64.ClosureResult
