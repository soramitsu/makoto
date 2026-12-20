import LocalCPrepare

/-!
The caller performs ++row before either operand of row <= count.
The update returns the incremented value, which the for statement
discards. The condition must still read both words from the new state.
The expected branch selects the next fragment. Choosing the other
branch has no completed execution in either operand order.
-/
namespace NativeProof.LocalCRowGuard
open LocalCFrame (Memory Visible Effect)
open LocalCEvaluation (Inserts Policy Event Eval Files)
open LocalCTest (word)
open LocalCHash (load perform readEvent loadInserts loadEval wordLoad Stored storeEval)
open LocalCPrepare (Run Updated bump bumpOp number increased bumpInserts)
open LocalCImages (Code)

def branch (row count : Nat) (again : Bool) : Code :=
  if again = decide (row ≤ count) then .done () else .stop

def test (v : Visible) (order again : Bool) : Code :=
  if order then
    load v 6968 8 fun count => load v 6960 8 fun row => branch row count again
  else
    load v 6960 8 fun row => load v 6968 8 fun count => branch row count again

def step (v : Visible) (order again : Bool) : Code :=
  bump v 6960 false fun _ => test v order again

def reads (u : Memory) (order : Bool) :=
  if order then [readEvent u 6968 8,readEvent u 6960 8]
  else [readEvent u 6960 8,readEvent u 6968 8]

def events (e : Effect) (u : Memory) (order : Bool) :=
  Event.access (bumpOp 6960 false) e :: reads u order

variable {v : Visible} {m u t : Memory} {p : Policy} {f g : Files} {es : List Event}
  {a n x total : Nat} {order again : Bool} {e : Effect}

theorem stepInserts (v : Visible) (order again : Bool) :
    Inserts v (step v order again) (step v order again) := by
  have both (i j : Nat) : Inserts v (branch i j again) (branch i j again) := by
    unfold branch
    split
    · exact .done
    · exact .stop
  apply bumpInserts
  intro _
  unfold test
  split
  · exact loadInserts fun j => loadInserts fun i => both i j
  · exact loadInserts fun i => loadInserts fun j => both i j

theorem loadTrace {k : Nat → Code} (got : word v m a n = some x) :
    Eval p (load v a n k) m f () t g es ↔
      ∃ tail, es = readEvent m a n :: tail ∧ Eval p (k x) m f () t g tail := by
  constructor
  · intro run
    obtain ⟨pub,ok,same,value⟩ := wordLoad got
    rw [load,perform,if_pos pub] at run
    cases run with
    | access also next =>
      cases Option.some.inj (ok.symm.trans also)
      simp only [same,value] at next
      exact ⟨_,rfl,next⟩
  · rintro ⟨_,rfl,next⟩
    exact loadEval got next

theorem branchTrace (i j : Nat) :
    Eval p (branch i j again) m f () t g es ↔
      again = decide (i ≤ j) ∧ t = m ∧ g = f ∧ es = [] := by
  unfold branch
  constructor
  · intro run
    split at run
    · cases run
      exact ⟨by assumption,rfl,rfl,rfl⟩
    · cases run
  · rintro ⟨eq,rfl,rfl,rfl⟩
    rw [if_pos eq]
    exact .done

theorem testTrace (row : word v u 6960 8 = some 2)
    (count : word v u 6968 8 = some total) :
    Eval p (test v order again) u f () t g es ↔
      again = decide (2 ≤ total) ∧ t = u ∧ g = f ∧ es = reads u order := by
  cases order <;>
    simp only [test,Bool.false_eq_true,if_false,if_true,loadTrace row,loadTrace count,branchTrace]
  all_goals
    constructor
    · rintro ⟨_,rfl,_,rfl,eq,rfl,rfl,rfl⟩
      exact ⟨eq,rfl,rfl,rfl⟩
    · rintro ⟨eq,rfl,rfl,rfl⟩
      exact ⟨_,rfl,_,rfl,eq,rfl,rfl,rfl⟩

theorem bumpTrace (store : Stored v m 6960 2 (bumpOp 6960 false) u e) :
    Eval p (step v order again) m f () t g es ↔
      ∃ tail, es = .access (bumpOp 6960 false) e :: tail ∧
        Eval p (test v order again) u f () t g tail := by
  constructor
  · intro run
    rw [step,bump,perform,if_pos store.allowed] at run
    cases run with
    | access also next =>
      cases Option.some.inj (store.step.symm.trans also)
      rw [store.memory] at next
      exact ⟨_,rfl,next⟩
  · rintro ⟨_,rfl,next⟩
    exact storeEval (k := fun _ => test v order again) store next

theorem stepTrace (p : Policy) (order : Bool) (row : word v m 6960 8 = some 1)
    (count : word v m 6968 8 = some total) :
    ∃ u e, Updated v m u 6960 2 ∧ word v u 6968 8 = some total ∧ number e = 2 ∧
      ∀ again t f g es, Eval p (step v order again) m f () t g es ↔
        again = decide (2 ≤ total) ∧ t = u ∧ g = f ∧ es = events e u order := by
  obtain ⟨u,e,store,result⟩ := increased row (by decide) false
  have update : Updated v m u 6960 2 := ⟨store.written,store.same⟩
  have kept := (update.keep (b := 6968) (n := 8) (by decide)).wordAt count
  refine ⟨u,e,update,kept,result,?_⟩
  intro again t f g es
  rw [bumpTrace store]
  simp only [testTrace update.got kept]
  constructor
  · rintro ⟨_,rfl,eq,rfl,rfl,rfl⟩
    exact ⟨eq,rfl,rfl,rfl⟩
  · rintro ⟨eq,rfl,rfl,rfl⟩
    exact ⟨_,rfl,eq,rfl,rfl,rfl⟩

theorem stepOK (p : Policy) (order : Bool) (row : word v m 6960 8 = some 1)
    (count : word v m 6968 8 = some total) :
    ∃ u, Run v p (step v order (decide (2 ≤ total))) m u ∧ Updated v m u 6960 2 := by
  obtain ⟨u,e,update,_,_,run⟩ := stepTrace p order row count
  exact ⟨u,⟨stepInserts ..,events e u order,
    fun f => (run _ u f f _).mpr ⟨rfl,rfl,rfl,rfl⟩⟩,update⟩

theorem wrongGuard (p : Policy) (order : Bool) (row : word v m 6960 8 = some 1)
    (count : word v m 6968 8 = some total) :
    ¬ Eval p (step v order (!(decide (2 ≤ total)))) m f () t g es := by
  obtain ⟨_,_,_,_,_,run⟩ := stepTrace p order row count
  intro bad
  have eq := ((run _ _ _ _ _).mp bad).1
  cases h : decide (2 ≤ total) <;> simp [h] at eq

run_cmd do
  checkNativeProofAxioms ``stepInserts
  checkNativeProofAxioms ``loadTrace
  checkNativeProofAxioms ``branchTrace
  checkNativeProofAxioms ``testTrace
  checkNativeProofAxioms ``bumpTrace
  checkNativeProofAxioms ``stepTrace
  checkNativeProofAxioms ``stepOK
  checkNativeProofAxioms ``wrongGuard

end NativeProof.LocalCRowGuard
