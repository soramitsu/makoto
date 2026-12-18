import LocalCTestLookup
import LocalCTestSpelling

/-!
The same initialized input suffices for two actual executions, with
a common result and a common list of original events. The file state
is unchanged on either side of this operand contract.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Visible Memory covered window initialized)
open LocalCEvaluation (Tree Policy Files Ready Inserts Eval Event)
open LocalStdioEffects (flush)

variable {α : Type} {v : Visible} {m u : Memory} {p : Policy} {f g : Files}
  {es : List Event} {x : α} {t : Test}

private theorem loadImage {addr n : Nat} {e : LocalCFrame.Effect}
    (seen : covered v ⟨addr,n⟩ true = true)
    (got : LocalCFrame.evaluate m (.load addr n) = some e) :
    LocalCFrame.install m (.load addr n) e = m ∧ bytes v m addr n = some e.reads := by
  constructor
  · funext j
    simp [LocalCFrame.install, LocalCFrame.target, LocalCFrame.inside]
  · cases live : (window m ⟨addr,n⟩).all initialized
    · simp [LocalCFrame.evaluate, LocalCFrame.source, live] at got
    · rw [bytes, if_pos (Bool.and_eq_true_iff.mpr ⟨seen, live⟩), (LocalCFrame.accesses got).2.1]
      rfl

theorem Read.finish {r : Read α}
    (exec : Eval p (r.emit v Tree.done) m f x u g es) :
    u = m ∧ g = f ∧ r.val v m = some x := by
  induction r generalizing es with
  | fail => cases exec
  | done =>
    cases exec
    exact ⟨rfl, rfl, rfl⟩
  | load role addr n next ih =>
    cases role <;> simp only [Read.emit] at exec <;> split at exec <;> try contradiction
    all_goals try cases exec
    all_goals
      rename_i got later
      obtain ⟨same, val⟩ := loadImage (v := v) (by assumption) got
      rw [same] at later
      obtain ⟨h, j, hit⟩ := ih _ later
      exact ⟨h, j, by rw [Read.val, val]; exact hit⟩

theorem paired {b : Bool} (p : Policy) (f : Files) (o : Order) (h : result v m t = some b) :
    result v m (erase t) = some b ∧
      ∃ es, Eval p (run v o (erase t)) m f b m f es ∧
        Eval p (run v o t) m (fun i => flush (f i)) b m (fun i => flush (f i)) es := by
  have got := (val_generate o t).trans h
  obtain ⟨events, exec⟩ := Read.exec (k := Tree.done) got
    (Eval.done (p := p) (f := fun i => flush (f i)))
  obtain ⟨_, _, original, _, _⟩ :=
    LocalCEvaluation.preserved (insertion v o t) (m := m) (f := f)
      (fun _ _ => rfl) (fun _ _ => rfl) exec
  obtain ⟨rfl, rfl, hit⟩ := Read.finish original
  exact ⟨(val_generate o (erase t)).symm.trans hit, _, original, exec⟩

theorem sitePair {site a b : Nat} (p : Policy) (f : Files) (o : Order)
    (known : siteTest site a b = some t) (ok : ValidSite v m site a b)
    (retained : additional site = false) :
    ∃ b es, result v m t = some b ∧ result v m (erase t) = some b ∧
      Eval p (run v o (erase t)) m f b m f es ∧
      Eval p (run v o t) m (fun i => flush (f i)) b m (fun i => flush (f i)) es := by
  obtain ⟨b, h⟩ := siteSafe known ok
  obtain ⟨hit, es, left, right⟩ := paired p f o h
  exact ⟨b, es, h, hit, left, right⟩

-- The missing index is a genuine extension failure. It is loaded by
-- a predicate argument but never by the original equality condition.
private def view : Visible := fun _ => true
private def sample (index : Bool) (x y : Nat) : Memory := fun i =>
  if i < 8 then if index then .byte 0 else .uninit
  else if 24 ≤ i && i < 32 then .byte (if i = 24 then Fin.ofNat 256 x else 0)
  else if 48 ≤ i && i < 56 then .byte (if i = 48 then Fin.ofNat 256 y else 0)
  else .freed

private def condition := lookup 0 16 40

private def shared : Memory := fun i =>
  if (16 ≤ i && i < 24) || (40 ≤ i && i < 48) then
    .byte (if i == 16 || i == 40 then 64 else 0)
  else if i == 64 then .byte 0
  else sample true 1 1 i

private def guardInput (err : Bool) : Memory := fun i =>
  if i < 4 then .byte (if err && i == 0 then 1 else 0) else .freed

theorem lookupControls :
    result view (sample true 0 0) condition = some true ∧
    result view (sample true 1 2) condition = some false ∧
    result view shared condition = some true ∧
    result view (sample true 1 1) condition = none ∧
    result view (sample true 9 0) condition = none ∧
    result view (sample false 1 2) (erase condition) = some false ∧
    result view (sample false 1 2) condition = none := by
  decide +kernel

theorem siteControls :
    (siteTest 7 0 16).bind (result view (guardInput true)) = some false ∧
    (siteTest 7 0 16).bind (result view (guardInput false)) = none ∧
    (siteTest 28 0 16).bind (result view (guardInput false)) = none ∧
    renderSite 7 true = none ∧ renderSite 9 true = none ∧ renderSite 42 false = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``Read.finish
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``sitePair
  checkNativeProofAxioms ``lookupControls
  checkNativeProofAxioms ``siteControls

end NativeProof.LocalCTest
