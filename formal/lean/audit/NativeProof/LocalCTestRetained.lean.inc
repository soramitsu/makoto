import LocalCTestSample

/-!
Retained tests have a common truth result and common original events.
The actual argument reads feed the private stream in evaluation order.
In particular local_limit receives both converted uint64_t arguments,
even when the final cleanup skips its log write.
-/
namespace NativeProof.LocalCTest.Retained
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Policy Files Eval Tree Inserts Ready chain)
open LocalCImages (CanOpen textOut fields)
open LocalCTransferLog (Clock)
open LocalCGuardLog (Returned guardParts localGuard localLimit guardSafe limitSafe cleanup)
open LocalStdioEffects (flush)
open Projection (takenInt)

structure Args where
  left : Nat
  right : Nat
  truth : Bool

def empty (truth : Bool) : Read Args := .done ⟨0, 0, truth⟩

def actual (o : Order) : Test → Read Args
  | .limit n l r body =>
    three (o n) (scalar .probe l) (scalar .probe r) (generate o body) fun x y b =>
      .done ⟨x % 2^64, y % 2^64, b⟩
  | t => (generate o t).seq empty

def bound (c : Clock) : Test → Prop
  | .guard n _ => n < 2^32 ∧ c.row ≤ 35
  | .limit n _ _ _ => n < 2^32
  | _ => False

def call (c : Clock) (a : Args) : Test → Tree Int
  | .guard n _ => localGuard c n (takenInt a.truth)
  | .limit n _ _ _ => localLimit c n a.left a.right (takenInt a.truth)
  | _ => .stop

def files (p : Policy) (f : Files) (c : Clock) (a : Args) : Test → Files
  | .guard n _ => textOut p f (guardParts c n (takenInt a.truth))
  | .limit n _ _ _ =>
    if c.row ≤ 35 then textOut p f (fields 68 c n a.left a.right (takenInt a.truth).toNat)
    else f
  | _ => f

def invoke (c : Clock) (t : Test) (a : Args) : Tree Bool :=
  chain (fun i => .done (i != 0)) (call c a t)

def observe (v : Visible) (o : Order) (c : Clock) (t : Test) :=
  (actual o t).emit v (invoke c t)

def Fits (a : Args) := a.left < 2^64 ∧ a.right < 2^64

variable {v : Visible} {p : Policy} {f g : Files} {m : Memory} {c : Clock}
  {t : Test} {a : Args}

theorem arguments (v : Visible) (o : Order) (t : Test) :
    Twin v ((generate o (erase t)).seq empty) (actual o t)
      (fun x y => x.truth = y.truth ∧ Fits y) := by
  have basic : Twin v ((generate o (erase t)).seq empty) ((generate o t).seq empty)
      (fun x y => x.truth = y.truth ∧ Fits y) :=
    (generate_insert o t).same fun b => by
      unfold empty
      exact Twin.ret ⟨rfl, by simp [Fits]⟩
  cases t <;> try exact basic
  rename_i n l r body
  have h := Twin.three (v := v) (E := fun x y : Args => x.truth = y.truth ∧ Fits y)
    (k := fun _ _ b => empty b)
    (l := fun x y b => .done ⟨x % 2^64, y % 2^64, b⟩)
    (o n) (scalar_added l) (scalar_added r) (generate_insert o body) (by
      rintro _ x _ y _ b _ _ rfl
      exact Twin.ret ⟨rfl, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩)
  have plain : three (o n) (.done 0) (.done 0) (generate o (erase body))
      (fun (_ _ : Nat) b => empty b) = (generate o (erase body)).seq empty := by
    unfold three two
    split <;> split <;> rfl
  rw [plain] at h
  exact h

theorem values (o : Order) (safe : Safe v m t) (valid : bound c t) :
    ∃ a, (actual o t).val v m = some a ∧ result v m t = some a.truth ∧ Fits a := by
  obtain ⟨b, h⟩ := safe
  cases t <;> try contradiction
  · exact ⟨⟨0,0,b⟩, by simp only [actual, Read.val_seq, val_generate, h]; rfl, h, by simp [Fits]⟩
  · rw [result] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, hb⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨⟨x % 2^64, y % 2^64, b⟩,
      by rw [actual, val_three, val_scalar, val_scalar, val_generate, hx, hy, hb]; rfl,
      by rw [result, hx, hy, hb]; rfl, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem returns (v : Visible) (p : Policy) (m : Memory) (f : Files)
    (clock : CanOpen c) (known : bound c t) (fits : Fits a) :
    Returned v p m f (takenInt a.truth) (call c a t) (files p f c a t) := by
  have truth : takenInt a.truth = 0 ∨ takenInt a.truth = 1 := by
    cases a.truth <;> decide
  cases t <;> try contradiction
  · exact guardSafe v p m f clock known.2 known.1 truth
  · rw [files]
    split
    · exact limitSafe v p m f clock (by assumption) known fits.1 fits.2 truth
    · exact cleanup v p m f (by omega) _ _ _ _

private theorem asTruth {q : Tree Int} {x : Int} {u : Memory} {es}
    (run : Eval p q m f x u g es) :
    Eval p (chain (fun i => .done (i != 0)) q) m f (x != 0) u g es := by
  induction run with
  | done => exact .done
  | access got _ ih => rw [chain]; exact .access got ih
  | probe got _ ih => rw [chain]; exact .probe got ih
  | send got _ ih => rw [chain]; exact .send got ih
  | forward got _ ih => rw [chain]; exact .forward got ih
  | log got _ ih => rw [chain]; exact .log got ih

private theorem back (b : Bool) : (takenInt b != 0) = b := by cases b <;> decide

theorem inserted (v : Visible) (o : Order) (clock : CanOpen c) (known : bound c t)
    (p : Policy) (m : Memory) (f : Files) :
    Inserts v (run v o (erase t)) (observe v o c t) := by
  have step := arguments v o t (fun a => Tree.done a.truth) (invoke c t) (by
    intro x y h
    have hit := (returns v p m f clock known h.2).inserted
    have got := LocalCEvaluation.sequence (k := fun i => .done (i != 0))
      (l := fun i => .done (i != 0)) hit (fun _ => .done)
    rw [chain, back] at got
    rw [← h.1] at got
    exact got)
  rw [Read.emit_seq] at step
  exact step

theorem paired (p : Policy) (f : Files) (o : Order) (clock : CanOpen c)
    (known : bound c t) (safe : Safe v m t) :
    let h := fun i => flush (f i)
    Inserts v (run v o (erase t)) (observe v o c t) ∧ Ready p (observe v o c t) m h ∧
    ∃ a es, (actual o t).val v m = some a ∧ result v m t = some a.truth ∧
      result v m (erase t) = some a.truth ∧
      Eval p (run v o (erase t)) m f a.truth m f es ∧
      Eval p (observe v o c t) m h a.truth m (files p h c a t) es := by
  let h := fun i => flush (f i)
  obtain ⟨a, args, truth, fits⟩ := values o safe known
  have related := inserted v o clock known p m h
  have tail := asTruth (returns v p m h clock known fits).run
  rw [back] at tail
  obtain ⟨es, exec⟩ := Read.exec (k := invoke c t) args tail
  obtain ⟨_, _, original, _, _⟩ :=
    LocalCEvaluation.preserved related (m := m) (f := f)
      (fun _ _ => rfl) (fun _ _ => rfl) exec
  obtain ⟨rfl, rfl, hit⟩ := Read.finish original
  exact ⟨related, LocalCEvaluation.necessary related exec, a, _, args, truth,
    (val_generate o (erase t)).symm.trans hit, original, exec⟩

theorem atSite {site x y : Nat} (p : Policy) (f : Files) (o : Order)
    (clock : CanOpen c) (row : site ≠ 41 → c.row ≤ 35)
    (known : siteTest site x y = some t) (retained : additional site = false)
    (ok : ValidSite v m site x y) :
    let h := fun i => flush (f i)
    Inserts v (run v o (erase t)) (observe v o c t) ∧ Ready p (observe v o c t) m h ∧
    ∃ a es, (actual o t).val v m = some a ∧ result v m t = some a.truth ∧
      result v m (erase t) = some a.truth ∧
      Eval p (run v o (erase t)) m f a.truth m f es ∧
      Eval p (observe v o c t) m h a.truth m (files p h c a t) es := by
  apply paired p f o clock _ (siteSafe known ok)
  unfold siteTest at known
  dsimp only at known
  split at known <;> try contradiction
  all_goals cases known
  all_goals simp only [bound]
  all_goals first | exact ⟨by decide, row (by decide)⟩ | decide

run_cmd do
  checkNativeProofAxioms ``arguments
  checkNativeProofAxioms ``values
  checkNativeProofAxioms ``returns
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``atSite

end NativeProof.LocalCTest.Retained
