import DeferredVerdict
import DeferredPrefix
import DeferredTrace

/-!
The first invalid row is identified in the original list. In particular,
the status and count seen by the assertion come from that same stop,
and the 96-byte record still represents all and only the accepted rows.
-/
namespace NiuePay.A64.Deferred.Failure
open NiuePay.Batch ColumnMemory ClosureFrame
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def Result (x : Regs) (m : Memory) (rows : List Row) (first panic slide : Word)
    (actual : Option Verdict.Exit) : Prop :=
  let report := DeltaStream.observe Plan.blank 0 rows
  Prefix.Refusal rows report ∧
  ∃ last, actual = some (.assertion (slide + panic) (slide + ClosureCalls.address first 281)
      (offset (sp x) 96) (offset (sp x) 112) last) ∧
    Trace.Evidence x 0 (Plan.slices rows Plan.ranges) last report ∧
    Sequence.Failed x last ∧ Verdict.Safe x m last

variable {image : List Nat} {first panic : Word} {x : Regs} {cols : Word} {b : Bases}
  {m : Memory} {rows : List Row}

theorem firstInvalid (code : Verdict.Code image first panic) (input : Verdict.Input x cols b m rows)
    (slide : Word) (noise : Send.Noise) (bad : ∃ r ∈ rows, ¬r.valid) :
    Result x m rows first panic slide (Verdict.execute image first panic slide x m noise) := by
  obtain ⟨r,h,f⟩ := bad
  have size : rows.length = 1000000 := input.source.size
  have refused : Plan.timed rows = none := by
    cases eq : Plan.timed rows with
    | none => rfl
    | some t => exact (f ((Plan.million size eq).1 r h)).elim
  have outcome := Verdict.verdict code input slide noise
  rw [refused, Verdict.Result] at outcome
  obtain ⟨last, actual, failed, safe⟩ := outcome
  obtain ⟨setup, st⟩ := Sequence.start input.privateSpace input.capture input.header input.source
  obtain ⟨cs, dec, _, ranges, sites⟩ := Path.bindings code.calls (prepared x m cols) slide
  have same := Path.chunksEq ranges rows
  have stop : Plan.invoke Plan.blank (Path.chunks rows cs) = none := by
    rw [same]
    exact refused
  obtain ⟨other, reached, evidence⟩ :=
    Trace.stopped input.privateSpace st rfl rfl sites noise 0 stop
  rw [same, Prefix.flatten size] at evidence
  have eq : other = last := by
    have jump := (ClosureCalls.linked code.calls slide).1
    rw [Verdict.execute, code.prefixEq, setup] at actual
    simp only [bind, Option.bind_some, dec,
      show (prepared x m cols).mem = startMem x m cols from rfl, reached,
      show (278 : Nat) ≠ 261 from by decide, if_false, if_true, jump, pure] at actual
    injection actual with heq
    injection heq
  subst other
  exact ⟨Prefix.refused size evidence.nonzero, last, actual, evidence, failed, safe⟩

#print axioms firstInvalid
end NiuePay.A64.Deferred.Failure
