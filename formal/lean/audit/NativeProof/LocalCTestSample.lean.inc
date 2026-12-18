import LocalCSplice
import LocalCTestCases
import LocalCGuardLog

/-!
At guarded samples the result of the inserted reads decides whether
the value object must be initialized. The guard line is written even
on the skipped path. The sample, if any, follows it on the same file.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Policy Files Eval Tree Inserts chain)
open LocalCImages (Code CanOpen Certified textOut)
open LocalCTransferLog (Clock)
open LocalCGuardLog (localGuard guardParts guardSafe)
open LocalCSample (Site Live statement execute enabled)
open LocalCSplice (samples reached)

variable {v : Visible} {m : Memory} {p : Policy} {f g : Files} {c : Clock}

private theorem follow {α : Type} {q : Tree α} {k : α → Code} {x : α}
    {t u : Memory} {h : Files} {es}
    (first : Eval p q m f x t g es) (last : Eval p (k x) t g () u h []) :
    Eval p (chain k q) m f () u h es := by
  induction first with
  | done => exact last
  | access got _ ih => rw [chain]; exact .access got (ih last)
  | probe got _ ih => rw [chain]; exact .probe got (ih last)
  | send got _ ih => rw [chain]; exact .send got (ih last)
  | forward got _ ih => rw [chain]; exact .forward got (ih last)
  | log got _ ih => rw [chain]; exact .log got (ih last)

theorem Read.extra_certified {α : Type} {r : Read α} {a : α} {k : α → Code}
    (got : r.val v m = some a) (all : ∀ b, Inserts v (.done ()) (k b))
    (tail : Certified v p m f (k a) g) :
    Certified v p m f (r.extra.emit v k) g := by
  refine ⟨Read.extra_insert r all, Read.extra_ready got tail.ready, ?_⟩
  induction r with
  | done =>
    simp [Read.val] at got
    cases got
    exact tail.run
  | fail => contradiction
  | load _ addr n next ih =>
    obtain ⟨bs, read, last⟩ := Option.bind_eq_some_iff.mp got
    unfold bytes at read
    split at read
    · rename_i valid
      obtain ⟨visible, live⟩ := Bool.and_eq_true_iff.mp valid
      cases read
      let action := LocalCFrame.Action.load addr n
      let e := LocalCFrame.plan action (LocalCFrame.window m ⟨addr,n⟩)
      have step : LocalCFrame.evaluate m action = some e := by
        simp [action, e, LocalCFrame.evaluate, LocalCFrame.source, LocalCFrame.target,
          LocalCFrame.legal, LocalCFrame.plan, live]
        simp [LocalCFrame.window]
      have same : LocalCFrame.install m action e = m := by
        funext i
        simp [LocalCFrame.install, action, LocalCFrame.inside, LocalCFrame.target]
      simp only [Read.extra, Read.emit, visible, ↓reduceIte]
      apply Eval.probe step
      rw [same]
      exact ih _ last
    · contradiction

inductive Projection where
  | success
  | previous

namespace Projection

def number : Projection → Nat
  | .success => 7
  | .previous => 9

def sample : Projection → Site
  | .success => ⟨3, .success, 23, false, "r", .result⟩
  | .previous => ⟨2, .previous, 24, false, "old", .value⟩

def primary (w : Projection) (err slot : Nat) : Nat :=
  match w with
  | .success => err
  | .previous => slot

def test (w : Projection) (err slot : Nat) : Test :=
  match w with
  | .success => .guard 7 (.both (.neg (.truth (.load err 4))) (.truth (.load (slot+8) 1)))
  | .previous => .guard 9 (.truth (.load slot 1))

def context (w : Projection) (guard : String) : String :=
  match w with
  | .success => "            if (" ++ guard ++
    ") local_sample(23, &(r.u.v0.f0.value), sizeof(r.u.v0.f0.value)); /* local observation */"
  | .previous => "        if (" ++ guard ++
    ") local_sample(24, &(old.value), sizeof(old.value)); /* local observation */"

theorem binding (w : Projection) (err slot : Nat) :
    w.sample ∈ samples ∧ siteTest w.number (w.primary err slot) slot = some (w.test err slot) ∧
    ∃ guard, (w.number, none, guard) ∈ siteSources ∧
      renderBound w.number (w.primary err slot) slot false = some guard ∧
      statement w.sample = w.context guard := by
  have mem : w.sample ∈ samples := by
    cases w
    · exact List.mem_of_getElem (l := samples) (i := 40) (h := by decide +kernel) rfl
    · exact List.mem_of_getElem (l := samples) (i := 41) (h := by decide +kernel) rfl
  refine ⟨mem, by cases w <;> rfl, ?_⟩
  have existsGuard : ∃ s, (w.number, none, s) ∈ siteSources ∧ statement w.sample = w.context s := by
    cases w
    · exact ⟨"local_guard(7, !!(!error && r.u.v0.f0.tag))", by decide +kernel, rfl⟩
    · exact ⟨"local_guard(9, !!(old.tag))", by decide +kernel, rfl⟩
  obtain ⟨guard, known, stmt⟩ := existsGuard
  exact ⟨guard, known, (matchesBound _ _ _ known).2, stmt⟩

def takenInt (taken : Bool) : Int := if taken then 1 else 0

def after (w : Projection) (c : Clock) (slot : Nat) (taken : Bool) : Code :=
  chain (fun r => execute w.sample c (r != 0) slot)
    (localGuard c w.number (takenInt taken))

def observe (w : Projection) (v : Visible) (o : Order) (c : Clock) (err slot : Nat) : Code :=
  (generate o (w.test err slot)).extra.emit v (w.after c slot)

def files (w : Projection) (p : Policy) (m : Memory) (f : Files)
    (c : Clock) (slot : Nat) (taken : Bool) :=
  LocalCSample.result w.sample p m
    (textOut p f (guardParts c w.number (takenInt taken))) c taken slot

-- The only selected payload is the value object at offset 16 or 8.
-- A missing option does not require any readable payload bytes.
def Payload (m : Memory) (addr : Nat) :=
  addr + 24 < 2^64 ∧ LocalCMove.Readable m addr 24

def Input (w : Projection) (v : Visible) (m : Memory) (err slot : Nat) : Prop :=
  match w with
  | .success => ∃ e, word v m err 4 = some e ∧ (e = 0 →
      ∃ tag, word v m (slot+8) 1 = some tag ∧ (tag ≠ 0 → Payload m (slot+16)))
  | .previous => ∃ tag, word v m slot 1 = some tag ∧ (tag ≠ 0 → Payload m (slot+8))

variable {w : Projection} {slot err : Nat}

theorem selected (ok : w.Input v m err slot) :
    ∃ b, result v m (w.test err slot) = some b ∧
      (enabled w.sample c b = true → Live w.sample m slot) := by
  cases w with
  | success =>
    obtain ⟨e, read, success⟩ := ok
    by_cases errZero : e = 0
    · obtain ⟨tag, got, live⟩ := success errZero
      refine ⟨tag != 0, by simp [test, result, operand, read, errZero, got], ?_⟩
      intro active
      change (tag != 0) = true at active
      obtain ⟨bound, payload⟩ := live (bne_iff_ne.mp active)
      exact ⟨by simp [sample], Nat.succ_ne_zero _, bound, payload⟩
    · exact ⟨false, by simp [test, result, operand, read, errZero], by simp [enabled, sample]⟩
  | previous =>
    obtain ⟨tag, got, live⟩ := ok
    refine ⟨tag != 0, by simp [test, result, operand, got], ?_⟩
    intro active
    change (tag != 0) = true at active
    obtain ⟨bound, payload⟩ := live (bne_iff_ne.mp active)
    exact ⟨by simp [sample], Nat.succ_ne_zero _, bound, payload⟩

private theorem branches (w : Projection) (slot : Nat) (v : Visible) (c : Clock) (x : Int) :
    Inserts v (.done ()) (execute w.sample c (x != 0) slot) := by
  rw [execute]
  split
  · rw [if_neg (show ¬ w.sample.pointer = true by cases w <;> decide)]
    exact LocalCSample.inserted v _
  · exact .done

theorem certified (p : Policy) (f : Files) (o : Order)
    (clock : CanOpen c) (row : c.row ≤ 35) (ok : w.Input v m err slot) :
    ∃ b, result v m (w.test err slot) = some b ∧
      Certified v p m f (w.observe v o c err slot) (w.files p m f c slot b) := by
  obtain ⟨b, answer, payload⟩ := selected (c := c) ok
  have number : w.number < 2^32 := by cases w <;> decide
  have truth : ∀ b, takenInt b = 0 ∨ takenInt b = 1 := by intro y; cases y <;> decide
  have added : ∀ y, Inserts v (.done ()) (w.after c slot y) := by
    intro y
    exact LocalCEvaluation.sequence (k := fun _ => .done ())
      (l := fun x => execute w.sample c (x != 0) slot)
      (guardSafe v p m f clock row number (truth y)).inserted (branches w slot v c)
  have step := guardSafe v p m f clock row number (truth b)
  have executeSample := reached (w.binding err slot).1 v p
    (textOut p f (guardParts c w.number (takenInt b))) (m := m) (c := c) (test := b)
    (slot := slot) (fun h => ⟨clock, row, payload h⟩)
  have run : Eval p (w.after c slot b) m f () m (w.files p m f c slot b) [] := by
    apply follow (k := fun x => execute w.sample c (x != 0) slot) step.run
    rw [show (takenInt b != 0) = b by cases b <;> decide]
    exact executeSample.run
  exact ⟨b, answer, Read.extra_certified ((val_generate o _).trans answer) added
    ⟨added b, LocalCEvaluation.necessary (added b) run, run⟩⟩

end Projection

run_cmd do
  checkNativeProofAxioms ``Read.extra_certified
  checkNativeProofAxioms ``Projection.binding
  checkNativeProofAxioms ``Projection.selected
  checkNativeProofAxioms ``Projection.certified

end NativeProof.LocalCTest
