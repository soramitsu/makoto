import DeferredImage
import SpillFailure

/-!
The same measured bytes as the earlier caller qualification. Only
the handoff and register projection change. Each call leaves its stack
and record effects in the memory observed by subsequent calls.
-/
namespace NiuePay.A64.Deferred.Physical.Image
open NiuePay.Batch ColumnMemory ClosureFrame
open NiuePay.A64.Deferred.Image (first panic bytes image)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem bound : Verdict.Code image first panic := by
  have h := NiuePay.A64.Deferred.Image.bound
  exact ⟨h.prefixEq, h.calls, h.suffixEq⟩

theorem counters (prior : Word) :
    (ClosureCalls.decode image first panic).map (Live.trace prior) =
      (ClosureCalls.decode image first panic).map (List.map Live.count) ∧
    (ClosureCalls.decode image first panic).map (Live.trace prior) =
      some (List.replicate 16 65535) := ⟨rfl, rfl⟩

def run (slide : Word) (x : Regs) (m : Memory) (noise : Send.Noise) :=
  (readWords bytes).bind fun insns => Verdict.execute insns first panic slide x m noise

variable {x : Regs} {cols : Word} {b : Bases} {m : Memory} {rows : List Row}

theorem outcome (input : Verdict.Input x cols b m rows) (slide : Word) (noise : Send.Noise) :
    Verdict.Result x m rows first panic slide (run slide x m noise) (Plan.timed rows) := by
  rw [run, NiuePay.A64.Deferred.Image.endian]
  exact Verdict.verdict bound input slide noise

theorem iffValid (input : Verdict.Input x cols b m rows) (slide : Word) (noise : Send.Noise) :
    (∃ ret, run slide x m noise = some (.ok ret)) ↔ ∀ r ∈ rows, r.valid := by
  rw [run, NiuePay.A64.Deferred.Image.endian]
  exact Verdict.iffValid bound input slide noise

theorem firstInvalid (input : Verdict.Input x cols b m rows) (slide : Word) (noise : Send.Noise)
    (bad : ∃ r ∈ rows, ¬r.valid) :
    Failure.Result x m rows first panic slide (run slide x m noise) := by
  rw [run, NiuePay.A64.Deferred.Image.endian]
  exact Failure.firstInvalid bound input slide noise bad

#print axioms bound
#print axioms counters
#print axioms outcome
#print axioms iffValid
#print axioms firstInvalid
end NiuePay.A64.Deferred.Physical.Image
