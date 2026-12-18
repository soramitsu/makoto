import LocalCDirectTests
import LocalCGuardLog

/-!
One complete logging order for the short-circuit lookup. In each
predicate the truth argument runs first, then the diagnostic lvalues in
any of their six orders. In particular, the nested comparison writes
its C line before the final P line. The inner memcmp arguments admit
all six orders. LocalCTestLookup covers other whole-argument orders
when projecting away the private output.
-/
namespace NativeProof.LocalCLoggedLookup
open LocalCFrame (Visible Memory covered)
open LocalCEvaluation (Policy Files Tree Inserts Ready Eval chain)
open LocalCGuardLog (Lookup Difference predicateSafe lookupPredicate)
open LocalCTransferLog (Clock)
open LocalCTest
open LocalCDirect (condition table harness)
open LocalCSource (atLine)

variable {α β : Type} {v : Visible} {m : Memory} {p : Policy} {o : Order}
  {c : Clock} {live : Bool} {x y z : Scalar} {a b : Test} {r s : Tree Bool}

structure Realizes (v : Visible) (p : Policy) (m : Memory) (o : Order)
    (t : Test) (code : Tree Bool) : Prop where
  inserted : Inserts v (run v o (erase t)) code
  exec : ∀ value, result v m t = some value → ∀ f, ∃ g es, Eval p code m f value m g es

private theorem join {q : Tree α} {k : α → Tree β} {u : α} {w : β}
    {f g h : Files} {t final : Memory} {es ns}
    (first : Eval p q m f u t g es) (last : Eval p (k u) t g w final h ns) :
    Eval p (chain k q) m f w final h (es ++ ns) := by
  induction first with
  | done => exact last
  | access got _ ih => rw [chain]; exact .access got (ih last)
  | probe got _ ih => rw [chain]; exact .probe got (ih last)
  | send got _ ih => rw [chain]; exact .send got (ih last)
  | forward got _ ih => rw [chain]; exact .forward got (ih last)
  | log got _ ih => rw [chain]; exact .log got (ih last)

private theorem emitChain (v : Visible) (q : Read α) (k : α → Tree β) :
    q.emit v k = chain k (q.emit v Tree.done) := by
  induction q with
  | done | fail => rfl
  | load role _ _ _ ih =>
    cases role <;> simp only [Read.emit] <;> split <;> simp only [chain, ih]

theorem bare (v : Visible) (p : Policy) (m : Memory) (o : Order) (a : Test) :
    Realizes v p m o a (run v o a) := by
  refine ⟨insertion .., ?_⟩
  intro u got f
  obtain ⟨es, exec⟩ := Read.exec (k := Tree.done) ((val_generate o a).trans got)
    (Eval.done (p := p) (f := f))
  exact ⟨f, _, exec⟩

def inverted (r : Tree Bool) := chain (fun x => .done (!x)) r

theorem neg (ha : Realizes v p m o a r) :
    Realizes v p m o (.neg a) (inverted r) := by
  constructor
  · simp only [run, erase, generate, Read.emit_seq, Read.emit]
    rw [emitChain]
    exact LocalCEvaluation.sequence ha.inserted fun _ => .done
  intro u got f
  rw [result] at got
  obtain ⟨x, h, eq⟩ := Option.bind_eq_some_iff.mp got
  cases eq
  obtain ⟨g, es, step⟩ := ha.exec x h f
  exact ⟨g, _, join (k := fun b => .done (!b)) step .done⟩

def branch (stop : Bool) (r s : Tree Bool) :=
  chain (fun x => if x = stop then .done stop else s) r

def binaryTest (stop : Bool) (a b : Test) := if stop then Test.either a b else Test.both a b

theorem binaryStep (stop : Bool) (ha : Realizes v p m o a r) (hb : Realizes v p m o b s) :
    Realizes v p m o (binaryTest stop a b) (branch stop r s) := by
  have raw : run v o (erase (binaryTest stop a b)) =
      branch stop (run v o (erase a)) (run v o (erase b)) := by
    simp only [branch, run, ← emitChain]
    cases stop <;> simp only [binaryTest, Bool.false_eq_true, if_true, if_false, erase, generate, Read.emit_seq]
    all_goals congr 1; funext u; cases u <;> rfl
  constructor
  · rw [raw]
    exact LocalCEvaluation.sequence ha.inserted (fun x => by
      by_cases h : x = stop
      · simp only [if_pos h]; exact .done
      · simp only [if_neg h]; exact hb.inserted)
  intro u got f
  have test : result v m (binaryTest stop a b) =
      (result v m a).bind (fun x => if x = stop then some stop else result v m b) := by
    cases stop <;> simp only [binaryTest, Bool.false_eq_true, if_true, if_false, result]
    all_goals congr 1; funext u; cases u <;> rfl
  rw [test] at got
  obtain ⟨x, h, next⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨g, es, step⟩ := ha.exec x h f
  have rest : ∃ out ns, Eval p (if x = stop then .done stop else s) m g u m out ns := by
    split
    · rename_i same
      rw [if_pos same] at next
      cases next
      exact ⟨_, _, .done⟩
    · rename_i other
      rw [if_neg other] at next
      exact hb.exec u next g
  obtain ⟨out, ns, last⟩ := rest
  exact ⟨out, _, join (k := fun x => if x = stop then .done stop else s) step last⟩

structure Triple where
  i : Nat
  x : Nat
  y : Nat

def args (role : LocalCFrame.Role) (order : Permutation) (x y z : Scalar) : Read Triple :=
  three order (scalar role x) (scalar role y) (scalar role z) fun i l r => .done ⟨i,l,r⟩

def bit (b : Bool) : Int := if b then 1 else 0

def report (c : Clock) (live : Bool) (n : Nat) (b : Bool) (t : Triple) : Tree Bool :=
  if predicateOK n t.i t.x t.y then
    chain (fun i => .done (i != 0)) (lookupPredicate c live t.i n t.x t.y (bit b))
  else .stop

def logged (v : Visible) (o : Order) (c : Clock) (live : Bool) (n : Nat)
    (x y z : Scalar) (r : Tree Bool) :=
  chain (fun b => (args .probe (o n) x y z).emit v (report c live n b)) r

theorem predStep (n : Nat) (x y z : Scalar) (ok : Lookup c live) (ha : Realizes v p m o a r) :
    Realizes v p m o (.predicate n x y z a) (logged v o c live n x y z r) := by
  have truth : ∀ b, bit b = 0 ∨ bit b = 1 := by intro b; cases b <;> decide
  have back : ∀ b, (bit b != 0) = b := by intro b; cases b <;> decide
  constructor
  · have extras : Twin v (.done (Triple.mk 0 0 0)) (args .probe (o n) x y z) (fun _ _ => True) := by
      have h := Twin.three (v := v) (E := fun _ _ : Triple => True)
        (k := fun _ _ _ => .done ⟨0,0,0⟩) (l := fun i l r => .done ⟨i,l,r⟩)
        (o n) (scalar_added x) (scalar_added y) (scalar_added z)
        (fun _ _ _ _ _ _ _ _ _ => Twin.ret trivial)
      have trivialArgs : three (o n) (.done 0) (.done 0) (.done 0)
          (fun (_ _ _ : Nat) => Read.done (Triple.mk 0 0 0)) = .done ⟨0,0,0⟩ := by
        unfold three two
        split <;> split <;> rfl
      rw [trivialArgs] at h
      exact h
    have tail : ∀ b, Inserts v (.done b) ((args .probe (o n) x y z).emit v (report c live n b)) := by
      intro b
      apply extras (fun _ => .done b) (report c live n b)
      intro _ t _
      rw [report]
      split
      · rename_i checked
        have hit := (predicateSafe v p m LocalStdioEffects.initial ok checked (truth b)).inserted
        have step := LocalCEvaluation.sequence (k := fun i => .done (i != 0))
          (l := fun i => .done (i != 0)) hit (fun _ => .done)
        rw [chain, back] at step
        exact step
      · exact .stop
    have step := LocalCEvaluation.sequence (k := Tree.done) ha.inserted tail
    rw [run, ← emitChain] at step
    exact step
  intro u got f
  rw [result] at got
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i check
  have eq := Option.some.inj h
  subst u
  obtain ⟨g, es, step⟩ := ha.exec b hb f
  have params : (args .probe (o n) x y z).val v m = some ⟨i,l,d⟩ := by
    simp [args, val_three, val_scalar, hi, hl, hd, Read.val]
  have send := (predicateSafe v p m g ok check (truth b)).run
  have finish := join (k := fun i => .done (i != 0)) send .done
  rw [back] at finish
  have call : Eval p (report c live n b ⟨i,l,d⟩) m g b m
      (LocalCGuardLog.send p (LocalCGuardLog.marked p g c 80) 5
        (LocalCGuardLog.predicateParts i n l d (bit b))) [] := by
    simp only [report, check, if_true]
    exact finish
  obtain ⟨ns, last⟩ := Read.exec (k := report c live n b) params call
  exact ⟨_, _, join (k := fun b => (args .probe (o n) x y z).emit v (report c live n b)) step last⟩


-- Decode the three program arguments once, then apply the actual
-- integer-valued library semantics before converting to C truth.
def compareCall (v : Visible) (c : Clock) (live : Bool) (delta : Difference) (t : Triple) : Tree Bool :=
  if compareOK t.i t.x t.y ∧ covered v ⟨t.i,t.y⟩ true ∧ covered v ⟨t.x,t.y⟩ true ∧
     t.i + t.y < 2^64 ∧ t.x + t.y < 2^64 then
    chain (fun rc => .done (decide (rc ≠ 0))) (LocalCGuardLog.lookupCompare c live delta t.i t.x t.y)
  else .stop

def cmp (v : Visible) (o : Order) (c : Clock) (live : Bool) (delta : Difference)
    (x y z : Scalar) := (args .program (o 4) x y z).emit v (compareCall v c live delta)

def Ends (v : Visible) (m : Memory) (x y z : Scalar) :=
  ∀ i l n, operand v m x = some i → operand v m y = some l → operand v m z = some n →
    compareOK i l n = true → i+n < 2^64 ∧ l+n < 2^64

variable {delta : Difference}

private theorem emitCompare (v : Visible) (o : Order) (x y z : Scalar) :
    run v o (.cmp x y z) = (args .program (o 4) x y z).emit v
      (fun t => (memcmp t.i t.x t.y).emit v Tree.done) := by
  unfold run args
  rw [generate, LocalCTest.compare]
  unfold three two
  split <;> split <;> simp only [Read.emit_seq, Read.emit, Bool.false_and, Bool.false_eq_true, if_false]

theorem compareStep (p : Policy) (o : Order) (ok : Lookup c live)
    (different : ∀ i j, i ≠ j → delta i j ≠ 0) (ends : Ends v m x y z) :
    Realizes v p m o (.lookupCompare x y z) (cmp v o c live delta x y z) := by
  constructor
  · rw [erase, emitCompare, cmp]
    have reads : Twin v (args .program (o 4) x y z) (args .program (o 4) x y z) := by
      apply Twin.three _ (scalar_kept x) (scalar_kept y) (scalar_kept z)
      rintro _ _ _ _ _ _ rfl rfl rfl
      exact Twin.ret rfl
    apply reads
    rintro ⟨i,l,n⟩ _ rfl
    rw [compareCall]
    split
    · rename_i h
      obtain ⟨valid, pubL, pubR, lo, hi⟩ := h
      change i+n < 2^64 at lo
      change l+n < 2^64 at hi
      have bound := (of_decide_eq_true valid).2.2.2
      simp only [memcmp, Read.emit_seq, fetch, Read.emit, pubL, pubR, if_true,
        LocalCGuardLog.lookupCompare, valid, LocalCGuardLog.loads, chain]
      apply Inserts.access (Bool.and_eq_true_iff.mpr ⟨pubL,rfl⟩)
      intro a
      apply Inserts.access (Bool.and_eq_true_iff.mpr ⟨pubR,rfl⟩)
      intro b
      have hit := (LocalCGuardLog.resultSafe v p m LocalStdioEffects.initial ok
        (left := i) (right := l) (by omega) (by omega) bound
        (LocalCGuardLog.result delta a b)).inserted
      have step := LocalCEvaluation.sequence (k := fun rc => .done (decide (rc ≠ 0)))
        (l := fun rc => .done (decide (rc ≠ 0))) hit (fun _ => .done)
      have eq : (a.reads != b.reads) = decide (LocalCGuardLog.result delta a b ≠ 0) := by
        simp [ne_eq, LocalCGuardLog.zero delta different]
        by_cases same : a.reads = b.reads <;> simp [same]
      rw [eq]
      exact step
    · exact .stop
  intro u got f
  rw [result, cmpValue] at got
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i valid
  simp at valid
  obtain ⟨lo, upper⟩ := ends i l n hi hl hn valid
  obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ys, hy, h⟩ := Option.bind_eq_some_iff.mp h
  have cover : ∀ a bs, bytes v m a n = some bs → covered v ⟨a,n⟩ true = true := by
    intro addr bs read
    unfold bytes at read
    split at read
    · exact (Bool.and_eq_true_iff.mp (by assumption)).1
    · contradiction
  have params : (args .program (o 4) x y z).val v m = some ⟨i,l,n⟩ := by
    simp [args, val_three, val_scalar, hi, hl, hn, Read.val]
  have truth := LocalCGuardLog.truth delta different hx hy
  simp only [memcmp, Read.val_seq, val_fetch, hx, hy, Option.bind_some, Read.val] at truth
  have step := (LocalCGuardLog.compared p f ok delta valid lo upper hx hy).2.2.2.1
  have last := join (k := fun rc => .done (decide (rc ≠ 0))) step .done
  have eq := Option.some.inj (h.symm.trans truth)
  rw [← eq] at last
  have tail : compareCall v c live delta ⟨i,l,n⟩ =
      chain (fun rc => .done (decide (rc ≠ 0))) (LocalCGuardLog.lookupCompare c live delta i l n) :=
    if_pos ⟨valid,cover _ _ hx,cover _ _ hy,lo,upper⟩
  rw [← tail] at last
  obtain ⟨es, exec⟩ := Read.exec (k := compareCall v c live delta) params last
  exact ⟨_, _, exec⟩

def expression (v : Visible) (o : Order) (c : Clock) (live : Bool) (delta : Difference)
    (idx stored query : Nat) : Tree Bool :=
  let atSlot := Scalar.load idx 8
  let x := Scalar.load (stored+8) 8
  let y := Scalar.load (query+8) 8
  let first := logged v o c live 1 atSlot x y (run v o (.eq x y))
  let empty := logged v o c live 2 atSlot x y (inverted (run v o (.truth x)))
  let equal := logged v o c live 3 atSlot x y
    (inverted (cmp v o c live delta (.load stored 8) (.load query 8) x))
  branch false first (branch true empty equal)

theorem refineLookup (p : Policy) (o : Order) (ok : Lookup c live)
    {i s q : Nat} (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (ends : Ends v m (.load s 8) (.load q 8) (.load (s+8) 8)) :
    Realizes v p m o (lookup i s q) (expression v o c live delta i s q) := by
  let atSlot := Scalar.load i 8
  let x := Scalar.load (s+8) 8
  let y := Scalar.load (q+8) 8
  exact binaryStep false (predStep 1 atSlot x y ok (bare v p m o (.eq x y)))
    (binaryStep true (predStep 2 atSlot x y ok (neg (bare v p m o (.truth x))))
      (predStep 3 atSlot x y ok (neg (compareStep p o ok different ends))))

theorem checkedLookup (p : Policy) (f : Files) (o : Order)
    {i s q : Nat} (ok : Lookup c live) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (distinct : [i,s,q,s+8,q+8].Nodup) (valid : Valid v m i s q)
    (ends : Ends v m (.load s 8) (.load q 8) (.load (s+8) 8)) :
    let h := fun j => LocalStdioEffects.flush (f j)
    let raw := run v o (erase (lookup i s q))
    let measured := expression v o c live delta i s q
    atLine table 267 (condition originalSource) ∧ atLine harness 271 (condition observedSource) ∧
    renderTest (slotName i s q) (lookup i s q) = some observedSource ∧
    renderTest (slotName i s q) (erase (lookup i s q)) = some originalSource ∧
    Inserts v raw measured ∧ Ready p measured m h ∧
    ∃ value out es, result v m (lookup i s q) = some value ∧
      result v m (erase (lookup i s q)) = some value ∧
      Eval p raw m f value m f es ∧ Eval p measured m h value m out es ∧
      LocalCEvaluation.matchesFiles f out := by
  have proof := refineLookup (i := i) p o ok different ends
  obtain ⟨value, got⟩ := lookupSafe valid
  obtain ⟨out, es, observed⟩ := proof.exec value got (fun j => LocalStdioEffects.flush (f j))
  obtain ⟨_, _, original, _, same⟩ :=
    LocalCEvaluation.preserved proof.inserted (m := m) (f := f)
      (fun _ _ => rfl) (fun _ _ => rfl) observed
  obtain ⟨rfl, rfl, hit⟩ := Read.finish original
  exact ⟨LocalCDirect.lookupText.1, LocalCDirect.lookupText.2, (matchesSlots distinct).1,
    (matchesSlots distinct).2, proof.inserted, LocalCEvaluation.necessary proof.inserted observed,
    value, out, es, got, (val_generate o _).symm.trans hit, original, observed, same⟩

run_cmd do
  checkNativeProofAxioms ``bare
  checkNativeProofAxioms ``neg
  checkNativeProofAxioms ``binaryStep
  checkNativeProofAxioms ``predStep
  checkNativeProofAxioms ``compareStep
  checkNativeProofAxioms ``refineLookup
  checkNativeProofAxioms ``checkedLookup

end NativeProof.LocalCLoggedLookup
