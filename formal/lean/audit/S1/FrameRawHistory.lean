import FrameRawDriver

/-! Only the type-checked program and an accepting source-value history
    are needed. Every intermediate typing obligation is derived, including
    all frames suspended behind the active callee. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

open RuntimeRefinement HostMatrixSource

def driver (p : Program) (f : TypedFn) : Driver Storage.Machine where
  initial := (Storage.driver p f).initial
  advance := fun x y => x = y ∨ next p x = some y
  finish := (Storage.driver p f).finish

variable {p : Program} {fs : Signatures} {f : TypedFn} {x : Storage.Machine} {calls : Calls}
    {id aid pid gid : Nat} {rows : List (List Coeff)} {ws : List Weight}

theorem history (checked : Checked p fs) (safe : Safe fs x.project) :
    Terminates (driver p f) x ↔ Terminates (Storage.driver p f) x := by
  constructor
  · intro h
    induction h with
    | endAt yes => exact .endAt yes
    | next go _ ih =>
      rcases go with rfl | step
      · exact ih safe
      obtain ⟨ran,after⟩ := move checked safe step
      exact .next (.inr ran) (ih after)
  · intro h
    induction h with
    | endAt yes => exact .endAt yes
    | next go _ ih =>
      rcases go with rfl | ran
      · exact ih safe
      exact .next (.inr ((step p safe).trans ran))
        (ih (preserved checked safe (Storage.advance ran)))

def covered (p : Program) (f : TypedFn) (calls : Calls) : Prop :=
  observed (driver p f) (Admission.trim calls)

theorem start {c w : List Nat} {n : Nat} (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) (generated : Admission.Generated c w n) :
    Safe fs (Storage.start f (params c w n)).project := by
  obtain ⟨_,_,made⟩ := generated
  obtain ⟨cw,ww,small⟩ := Admission.fits made
  rw [Storage.initial]
  apply first valid
  rw [sig]
  exact ⟨cw,ww,⟨rfl,.inl ⟨rfl,small⟩⟩,True.intro⟩

theorem equivalent (checked : Checked p fs) (valid : f.valid fs = true)
    (sig : f.signature.params = Admission.signature) :
    covered p f calls ↔ Storage.covered p f calls := by
  constructor
  · intro seen c w n yes
    obtain ⟨x,init,done⟩ := seen c w n yes
    change x = Storage.start f (params c w n) at init
    subst x
    exact ⟨_,rfl,(history checked (start valid sig yes.1)).mp done⟩
  · intro seen c w n yes
    obtain ⟨x,init,done⟩ := seen c w n yes
    change x = Storage.start f (params c w n) at init
    subst x
    exact ⟨_,rfl,(history checked (start valid sig yes.1)).mpr done⟩

theorem agrees (checked : Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature)
    (source : covered p f calls) : Cursor.agrees p f calls :=
  Storage.agrees ((equivalent checked (checked _ _ target).2 sig).mp source)

theorem production (checked : Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (source : covered p f calls) (ok : Host calls rows ws (.ok true)) :
    RuntimeVerdict.defaultCheck p id rows ws = some true :=
  Cursor.production target sig entry (agrees checked target sig source) ok

theorem sound (checked : Checked p fs) (target : p id = some f)
    (sig : f.signature.params = Admission.signature)
    (entry : erased p id = some (Matrix.compiled aid pid gid))
    (adder : erased p aid = some Addition.compiled)
    (product : erased p pid = some (Product.compiled aid))
    (cmp : erased p gid = some Comparison.compiled)
    (source : covered p f calls) (xs : List Int)
    (width : ∀ row ∈ rows, row.length = xs.length + 1)
    (ok : Host calls rows ws (.ok true)) :
    ¬ (∀ row ∈ rows, 0 ≤ NativeProof.value (HostMatrix.sourceRow row) xs) :=
  Cursor.sound target sig entry adder product cmp (agrees checked target sig source) xs width ok

end NativeProof.Frames.Raw
