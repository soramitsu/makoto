import CaptureEncoding
import CaptureRetail
import CaptureLayout

/-!
From a seed, arbitrary unused bytes and a memory layout to an actual
returned tuple. No validity, populated memory or precomputed answer
is an input. Use the same layout to run invalid test cases.
-/
namespace NiuePay.A64.Deferred.Capture.Initialized
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
attribute [local irreducible] Retail.generate run ClosureFrame.output

structure Arena where
  p : Word
  s : Word
  b : Bases
  layout : Layout s b
  room : p.toNat + 160000000 < 2^64
  aligned : p.toNat % 8 = 0
  frame : (receipts p).separate (arena s)
  apart : ∀ c, c < 8 → (receipts p).separate (extent b c)

def concrete : Arena :=
  ⟨Example.input, Example.stack, Example.buffers, Example.layout, Example.room,
    Example.aligned, Example.frame, Example.apart⟩

structure Context where
  space : Arena
  old : Memory
  fill : Encoding.Fill
  x : Regs
  slide : Word
  noise : Physical.Send.Noise

def initial (c : Context) (rs : List Receipt) :=
  Encoding.write c.old c.space.p rs c.fill

def execute (c : Context) (rs : List Receipt) :=
  run (initial c rs) c.space.p c.space.s c.space.b c.x c.slide c.noise

variable {rs : List Receipt}

theorem placed (c : Context) (size : rs.length = 1000000) :
    Source (initial c rs) c.space.p rs :=
  Encoding.source c.old c.fill (by rw [size]; exact c.space.room) c.space.aligned

/-- The saved image is the one after writing the input. It includes
the original padding and the unused payloads from this run. -/
theorem preserved (c : Context) (size : rs.length = 1000000) :
    ∃ e, execute c rs = some e ∧ ∀ q, (receipts c.space.p).contains q →
      finalMemory e q = initial c rs q :=
  intact c.space.layout (placed c size) size c.space.frame c.space.apart c.x c.slide c.noise

def Correct (c : Context) (rs : List Receipt) :=
  ∃ ret t, execute c rs = some (.ok ret) ∧
    readTuple ret.mem (destination c.space.s) = some t ∧
    Sums Plan.blank t (fun weight => ((rs.map project).map weight).sum) ∧
    ret.sp = c.space.s ∧ ret.target = c.slide + Code.linked.resume ∧
    ∀ q, (receipts c.space.p).contains q → ret.mem q = initial c rs q

theorem success (c : Context) (size : rs.length = 1000000) (good : ∀ r ∈ rs, valid r) :
    Correct c rs := by
  have src := placed c size
  obtain ⟨ret, ok⟩ := (iffValid c.space.layout src size c.x c.slide c.noise).mpr good
  obtain ⟨_, _, result⟩ := outcome c.space.layout src size c.x c.slide c.noise
  obtain ⟨e, check, safe⟩ := preserved c size
  unfold execute at check
  cases how : Plan.timed (rs.map project) with
  | none =>
    rw [how, Physical.Verdict.Result] at result
    obtain ⟨_, fail, _⟩ := result
    rw [ok] at fail
    cases Option.some.inj fail
  | some t =>
    rw [how, Physical.Verdict.Result] at result
    obtain ⟨last, exit, tuple, _, sums, _⟩ := result
    rw [exit] at check
    cases Option.some.inj check
    exact ⟨_, t, exit, tuple, sums, rfl, rfl, safe⟩

theorem seeded (c : Context) (state : Word) :
    Correct c (Retail.generate 1000000 state) :=
  success c (Retail.count _ state) (Retail.allValid _ state)

theorem measured (old : Memory) (fill : Encoding.Fill) (x : Regs)
    (slide : Word) (noise : Physical.Send.Noise) :
    Correct ⟨concrete, old, fill, x, slide, noise⟩ (Retail.generate 1000000 Retail.seed) :=
  seeded _ _

#print axioms placed
#print axioms preserved
#print axioms success
#print axioms seeded
#print axioms measured
end NiuePay.A64.Deferred.Capture.Initialized
