import LocalCImages

/-!
Read the scalar arguments supplied to a private lookup observer. Each
label denotes a conversion, regardless of whether its address coincides
with another. The order is any permutation of all labels. This applies
to independent lvalues with no changes to their memory between reads.
-/
namespace NativeProof.LocalCBucket
open LocalCFrame (Region Memory Visible)
open LocalCEvaluation (Inserts Policy Files)
open LocalCMove (Readable)
open LocalCImages (Code Certified observe observeInserts observeSafe scalar)

variable {ι : Type} [DecidableEq ι] {v : Visible} {m : Memory} {p : Policy} {f g : Files}

abbrev Values (ι : Type) := ι → Nat

def readAll (loc : ι → Region) (k : Values ι → Code) :
    List ι → Values ι → Code
  | [], values => k values
  | i::order, values =>
    observe (loc i).base (loc i).size fun x =>
      readAll loc k order (fun j => if j = i then x else values j)

def gather (loc : ι → Region) (order : List ι) (k : Values ι → Code) :=
  readAll loc k order (fun _ => 0)

def image (m : Memory) (loc : ι → Region) : Values ι :=
  fun i => scalar m (loc i).base (loc i).size

variable {k : Values ι → Code} {loc : ι → Region} {order labels : List ι}

theorem readsInserted (tail : ∀ vs, Inserts v (.done ()) (k vs)) (vs : Values ι) :
    Inserts v (.done ()) (readAll loc k order vs) := by
  induction order generalizing vs with
  | nil => exact tail _
  | cons i order ih => exact observeInserts fun _ => ih _

theorem gathered (complete : ∀ i, i ∈ labels) (perm : order.Perm labels)
    (live : ∀ i, Readable m (loc i).base (loc i).size)
    (tail : ∀ vs, Inserts v (.done ()) (k vs))
    (run : Certified v p m f (k (image m loc)) g) :
    Certified v p m f (gather loc order k) g := by
  have aux : ∀ (rest : List ι) (vs : Values ι),
      (∀ i, i ∉ rest → vs i = image m loc i) →
      Certified v p m f (readAll loc k rest vs) g := by
    intro rest
    induction rest with
    | nil =>
      intro vs loaded
      rw [show vs = image m loc from funext fun i => loaded i List.not_mem_nil]
      exact run
    | cons i rest ih =>
      intro vs loaded
      rw [readAll]
      apply observeSafe (live i) (fun _ => readsInserted tail _)
      apply ih
      intro j later
      by_cases eq : j = i
      · rw [if_pos eq, eq]; rfl
      · rw [if_neg eq]
        exact loaded j (by simp [eq,later])
  exact aux order _ fun i absent => False.elim (absent (perm.mem_iff.mpr (complete i)))

-- A field may be read from an enclosing live object. No initialized
-- padding or extra bytes are required beyond the supplied range.
theorem subregion {base extent shift size : Nat}
    (live : Readable m base extent) (bound : shift+size ≤ extent) :
    Readable m (base+shift) size := by
  intro i hi
  rw [Nat.add_assoc]
  exact live _ (by omega)

run_cmd do
  checkNativeProofAxioms ``readsInserted
  checkNativeProofAxioms ``gathered
  checkNativeProofAxioms ``subregion

end NativeProof.LocalCBucket
