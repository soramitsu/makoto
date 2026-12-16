import ClosureReturn

/-!
One Rust call, from the observed argument registers to the return
to its own continuation. The adapter creates descriptors in its own
frame. The caller sees the same public bytes as a direct record update.
The SP convention and tag interpretation remain ABI assumptions.
-/
namespace NiuePay.A64.ClosureBridge
open NiuePay.Batch ColumnMemory RecordMemory DescriptorMemory AdapterExit AdapterGuard
open AdapterCall ClosureReturn Count.Trace
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {x : Regs} {m : Memory} {b : Bases} {n : Lengths}
  {slide : Word} {a : Handoff} {t : Totals} {out : Outcome Totals}

def resultRegs (sp : Word) (out : Outcome Totals) : Regs := fun r =>
  if r = 0 then out.accepted else if r = 1 then BitVec.ofNat 64 out.code
  else if r = 31 then sp else 0

def updated (a : Handoff) (out : Outcome Totals) :=
  writeFields a.args.mem a.args.totals out.totals slots

def Resumes {α : Type} (slide : Word) (x : Regs) (a : Handoff)
    (path : Handler α → Option α) (c : Context) (out : Outcome Totals) : Prop :=
  ∃ before cpu, (∀ k, path k = k true before) ∧
    Reached c before cpu a.args.totals a.args.mem (updated a out) ∧
    finish c cpu = some (.ret out) ∧
    scalar c (cpu.x 0) = some out.accepted ∧
    statusBits (cpu.x 1) = some (BitVec.ofNat 64 out.code) ∧
    out.code < 256 ∧
    ∀ v : FrameBytes.Values,
      linkBits a v cpu = slide + (AdapterCall.start + 72*4) ∧
      resumeAt slide (linkBits a v cpu) (resultRegs (stack x) out) (updated a out) =
        some ⟨x 31, x 29, x 30, x 30, out.accepted, BitVec.ofNat 64 out.code⟩

theorem resumes {α : Type} {path : Handler α → Option α} {c : Context}
    (f : Frame x) (v : Columns (input x) m b n)
    (sent : handoff slide x m = some a)
    (same : a.args.totals = x 0)
    (sep : (area x).separate (totalsArea (x 0)))
    (apart : Separation b n .carry (x 0) (stack x))
    (done : Committed path c a.args.mem a.args.totals out) :
    Resumes slide x a path c out := by
  obtain ⟨before, visit, _, returned⟩ := done.reached
  obtain ⟨cpu, reached, ret⟩ := afterStores returned
  obtain ⟨cnt, code, _⟩ := values ret
  have writes : LocalWrites a.args.mem (updated a out) b n .carry (x 0) (stack x) := by
    refine ⟨apart, fun q changed => .inl ?_⟩
    rw [← same]
    exact Classical.byContradiction fun h => changed (done.outside q h)
  have result := fun z => linkedReturn f v sent sep writes ret z
    (resultRegs (stack x) out) rfl cnt code
  refine ⟨before, cpu, visit, reached, ret, cnt, code, ?_, fun z =>
    ⟨(result z).1, (result z).2.2⟩⟩
  have small : FrameBytes.Values → out.code < 256 := fun z => (result z).2.1
  exact small ⟨fun _ => 0, fun _ => 0⟩

/-- The same row reader must account for the entry-to-head path and the
row that exits. Every successful edge returns through its own CPU. -/
def Edges (slide : Word) (x : Regs) (a : Handoff) (lens : Lengths) (t : Totals)
    (read : Count.Reader) (out : Outcome Totals) : Prop :=
  (Count.entry lens t = some (.done out) ∧
    Resumes slide x a (entryPath lens t) ⟨lens,t,none⟩ out) ∨
  ∃ fast i u r, (Count.machine lens t read).path .entry (.head fast i u) ∧
    read i u = some r ∧ Count.iteration fast lens i u r = some (.ret out) ∧
    Resumes slide x a (rowPath fast lens i u r) ⟨lens,u,some (i,r)⟩ out

/-- Memory under the outgoing adapter frame may differ from the
caller's abstract snapshot. The equality covers all other bytes. -/
def Linked (slide : Word) (x : Regs) (m : Memory) (t : Totals)
    (read : Count.Reader) (out : Outcome Totals) : Prop :=
  ∃ a, handoff slide x m = some a ∧ a.args.totals = x 0 ∧
    AdapterCall.lengths a.args = some (sliceLengths (x 3 - x 2)) ∧
    readTotals a.args.mem a.args.totals = some t ∧
    Count.dispatch slide a = Count.entry (sliceLengths (x 3 - x 2)) t ∧
    Edges slide x a (sliceLengths (x 3 - x 2)) t read out ∧
    ∀ q, ¬(area x).contains q →
      updated a out q = writeFields m (x 0) out.totals slots q

theorem linked {read : Count.Reader}
    (f : Frame x) (v : Columns (input x) m b n)
    (valid : validRange n (x 2) (x 3)) (rep : Represents m (x 0) t)
    (sep : (area x).separate (totalsArea (x 0)))
    (apart : Separation b n .carry (x 0) (stack x))
    (run : (Count.machine (sliceLengths (x 3 - x 2)) t read).returns .entry out)
    (slide : Word) : Linked slide x m t read out := by
  have frame : Frame (ready x n) := ⟨f.room, f.aligned⟩
  let a : Handoff := ⟨delivered (ready x n) m b, slide + batch, slide + (AdapterCall.start + 72*4)⟩
  have sent : handoff slide x m = some a := by
    rw [linkedCall f v, if_pos valid]
  have same : a.args.totals = x 0 := rfl
  have packed : AdapterCall.lengths a.args = some (sliceLengths (x 3 - x 2)) ∧
      Represents a.args.mem a.args.totals t :=
    inputs (m := m) (t := t) frame rep sep b
  obtain ⟨lens, init⟩ := packed
  refine ⟨a, sent, same, lens, init.read, ?_, ?_, ?_⟩
  · rw [Count.dispatchEq, callee f v sent rep sep, Count.entryEq,
      Grouped.selector, if_pos (sliceShape valid)]
    rfl
  · rcases Count.actualReturn (sliceShape valid) init run with
      direct | ⟨fast,i,u,r,arrived,got,step,done⟩
    · exact .inl ⟨direct.1, resumes f v sent same sep apart direct.2⟩
    · exact .inr ⟨fast, i, u, r, arrived, got, step, resumes f v sent same sep apart done⟩
  · intro q away
    rw [updated, same, byteImage rep.toValid _ _ (.refl slots),
      byteImage rep.toValid m _ (.refl slots)]
    have eq : a.args.mem q = m q := outsideFrame frame q away
    rw [eq]

#print axioms resumes
#print axioms linked
end NiuePay.A64.ClosureBridge
