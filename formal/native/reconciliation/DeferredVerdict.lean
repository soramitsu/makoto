import DeferredSequence

/-!
Return from a successful closure, or transfer to the assertion handler
at the first refused call. The input is one register file and one byte
memory. No final tuple, success flag or per-call assertion outcome is
supplied by the caller. Execution of the assertion handler is outside
this model.
-/
namespace NiuePay.A64.Deferred.Verdict
open NiuePay.Batch ColumnMemory ClosureFrame
open Path (lengths)
open Send (Noise)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

inductive Exit where
  | ok (ret : ClosureFrame.Return)
  | assertion (pc lr actual expected : Word) (mem : Memory)

structure Code (image : List Nat) (first panic : Word) : Prop where
  prefixEq : image.take 14 = prefixWords
  calls : ClosureCalls.agrees image first panic = true
  suffixEq : (image.drop 261).take 17 = suffixWords

def execute (image : List Nat) (first panic slide : Word) (x : Regs) (m : Memory)
    (noise : Noise) : Option Exit := do
  let s ← ClosureFrame.start (image.take 14) x m
  let cs ← ClosureCalls.decode image first panic
  let (last, next) ← Sequence.calls image first slide x s noise s.mem cs
  if next = 261 then
    return .ok (← ClosureFrame.finish ((image.drop next).take 17) (Path.live s) last)
  else if next = 278 then
    let (pc, lr) ← ClosureCalls.jump image first slide 280
    return .assertion pc lr (s.fp - 64) (s.fp - 48) last
  else none

structure Input (x : Regs) (cols : Word) (b : Bases) (m : Memory) (rows : List Row) : Prop where
  privateSpace : View480.Private x cols b lengths
  capture : read64 m (x 0) = some cols
  header : ClosureMemory.Header m cols b lengths
  source : Backing m b lengths rows

variable {image : List Nat} {first panic : Word} {x : Regs} {cols : Word} {b : Bases}
  {m : Memory} {rows : List Row}

def Safe (x : Regs) (m last : Memory) :=
  ∀ q, ¬(View480.space x).contains q → last q = m q

def Result (x : Regs) (m : Memory) (rows : List Row) (first panic slide : Word)
    (actual : Option Exit) (expected : Option Totals) : Prop :=
  match expected with
  | none =>
    ∃ last, actual = some (.assertion (slide + panic) (slide + ClosureCalls.address first 281)
        (offset (sp x) 96) (offset (sp x) 112) last) ∧
      Sequence.Failed x last ∧ Safe x m last
  | some t =>
    ∃ last, actual = some (.ok (returned x last t)) ∧
      readTuple (output x last t) (x 8) = some t ∧
      RecordMemory.Represents (output x last t) (x 8) (tuple t) ∧
      Sums Plan.blank t (fun weight => (rows.map weight).sum) ∧
      ∀ q, ¬(View480.space x).contains q → ¬(totalsArea (x 8)).contains q →
        output x last t q = m q

private theorem before (p : View480.Private x cols b lengths) :
    Safe x m (startMem x m cols) := by
  intro q h
  obtain ⟨lo, mid, hi⟩ := View480.splitStack p
  have top := (spBounds p.frame).1
  apply outsideFrame p.frame
  unfold Region.contains at h
  change ¬((sp x).toNat ≤ q.toNat ∧ q.toNat < (sp x).toNat + 176)
  omega

private theorem argument (p : Word) :
    offset p 160 - 64 = offset p 96 ∧ offset p 160 - 48 = offset p 112 := by
  simp only [offset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

theorem verdict (code : Code image first panic) (input : Input x cols b m rows)
    (slide : Word) (noise : Noise) :
    Result x m rows first panic slide (execute image first panic slide x m noise) (Plan.timed rows) := by
  obtain ⟨p, capture, header, source⟩ := input
  obtain ⟨setup, st⟩ := Sequence.start p capture header source
  obtain ⟨cs, dec, _, ranges, sites⟩ := Path.bindings code.calls (prepared x m cols) slide
  obtain ⟨last, stable, same, finish⟩ := Sequence.iterate p st rfl rfl sites noise
  have safe : Safe x m last :=
    fun q h => (same q h).trans (before p q h)
  rw [Path.chunksEq ranges] at finish
  change Sequence.Matches x last (Plan.timed rows) _ at finish
  rw [execute, code.prefixEq, setup]
  simp only [bind, Option.bind_some, dec]
  rw [show (prepared x m cols).mem = startMem x m cols from rfl]
  cases checked : Plan.timed rows with
  | none =>
    rw [checked, Sequence.Matches] at finish
    obtain ⟨reached, failure⟩ := finish
    have jump := (ClosureCalls.linked code.calls slide).1
    refine ⟨last, ?_, failure, safe⟩
    have fp : (prepared x m cols).fp = offset (sp x) 160 := rfl
    rw [reached]
    simp only [Option.bind_some, show (278 : Nat) ≠ 261 from by decide,
      if_false, if_true, jump, fp, (argument (sp x)).1, (argument (sp x)).2, pure]
  | some t =>
    rw [checked, Sequence.Matches] at finish
    obtain ⟨reached, rep⟩ := finish
    obtain ⟨done, bytes, untouched⟩ :=
      ClosureFrame.result p.frame stable rep.read (Path.live (prepared x m cols)) rfl rfl
    have size : rows.length = 1000000 := source.size
    refine ⟨last, ?_, ClosureFrame.observe p.frame last t, bytes, (Plan.million size checked).2,
      fun q h outside => (untouched q outside).trans (safe q h)⟩
    rw [reached]
    simp only [Option.bind_some, if_true, code.suffixEq, done, pure]

theorem iffValid (code : Code image first panic) (input : Input x cols b m rows)
    (slide : Word) (noise : Noise) :
    (∃ ret, execute image first panic slide x m noise = some (.ok ret)) ↔
      ∀ r ∈ rows, r.valid := by
  have size : rows.length = 1000000 := input.source.size
  rw [← Plan.iffValid size]
  have got := verdict code input slide noise
  cases h : Plan.timed rows with
  | none =>
    rw [h, Result] at got
    obtain ⟨_, bad, _⟩ := got
    simp [bad]
  | some t =>
    rw [h, Result] at got
    obtain ⟨_, ok, _⟩ := got
    simp [ok]

#print axioms verdict
#print axioms iffValid
end NiuePay.A64.Deferred.Verdict
