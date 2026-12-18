import LocalCLookupIO
import LocalCTestSafety

/-!
A 24-byte struct return initializes a fresh caller local. The value
comes from the retained load. Each of the three subsequent lvalue
conversions can be derived from the corresponding source bytes.
The storage may initially contain uninitialized bytes.
-/
namespace NativeProof.LocalCAggregate
open LocalCFrame (Memory Visible Effect Action Cell Byte inside window value target
  evaluate install initialized permit covered plan)
open LocalCEvaluation (Policy Files Tree Event Eval Inserts)
open LocalCMove (Readable Writable Public)
open LocalCGuardLog (effect)
open LocalCImages (scalar)
open LocalCTest (bytes word)

variable {src dst start n off : Nat} {m : Memory} {v : Visible}

def store (dst : Nat) (e : Effect) : Tree Effect :=
  if e.reads.length = 24 then .access (.store dst e.reads) .done else .stop

def action (m : Memory) (src dst : Nat) : Action :=
  .store dst (effect m src 24).reads

def written (m : Memory) (src dst : Nat) : Effect := plan (action m src dst) []
def saved (m : Memory) (src dst : Nat) := install m (action m src dst) (written m src dst)
def event (m : Memory) (src dst : Nat) := Event.access (action m src dst) (written m src dst)

theorem width (m : Memory) (src : Nat) : (effect m src 24).reads.length = 24 := by
  simp [effect, plan, window]

theorem storeInserts (pub : Public v dst 24) (e : Effect) :
    Inserts v (store dst e) (store dst e) := by
  unfold store
  split
  · rename_i size
    apply Inserts.access _ (fun _ => .done)
    simp only [permit, LocalCFrame.source, target, size]
    exact Bool.and_eq_true_iff.mpr ⟨rfl, (Bool.and_eq_true_iff.mp (LocalCLookupIO.publicLoad pub)).1⟩
  · exact .stop

theorem storeEval (p : Policy) (f : Files) (src : Nat) (space : Writable m dst 24) :
    Eval p (store dst (effect m src 24)) m f (written m src dst) (saved m src dst) f
      [event m src dst] := by
  have success : evaluate m (action m src dst) = some (written m src dst) := by
    simp [evaluate, action, LocalCFrame.legal, LocalCFrame.source, target, width,
      LocalCFrame.writable, plan, written]
    simp [window]
    exact space
  rw [store, if_pos (width m src)]
  exact .access success .done

theorem outside {j : Nat} (h : ¬ inside ⟨dst,24⟩ j) : saved m src dst j = m j := by
  simp only [saved, install, action, target, width, if_neg h]

theorem copied (live : Readable m src 24) {i : Nat} (bound : i < 24) :
    saved m src dst (dst+i) = m (src+i) := by
  obtain ⟨x, hx⟩ := live i bound
  simp [saved, written, install, action, effect, target, plan, window, inside, bound, hx,
    value]

theorem range (live : Readable m src 24) (within : off+n ≤ 24) :
    window (saved m src dst) ⟨dst+off,n⟩ = window m ⟨src+off,n⟩ := by
  apply List.ext_getElem
  · simp [window]
  · intro i hi _
    simp [window] at hi ⊢
    rw [Nat.add_assoc, Nat.add_assoc]
    exact copied live (by omega)

theorem available (live : Readable m src 24) : Readable (saved m src dst) dst 24 := by
  intro i bound
  rw [copied live bound]
  exact live i bound

theorem publicBytes (pub : Public v start n) (live : Readable m start n) :
    bytes v m start n = some ((window m ⟨start,n⟩).map value) := by
  have ok : (window m ⟨start,n⟩).all initialized = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb⟩ := live i (List.mem_range.mp hi)
    simp [initialized, hb]
  have visible : covered v ⟨start,n⟩ true = true :=
    (Bool.and_eq_true_iff.mp (LocalCLookupIO.publicLoad pub)).1
  simp [bytes, visible, ok]

theorem publicWord (pub : Public v start n) (live : Readable m start n) :
    word v m start n = some (scalar m start n) := by
  rw [word, publicBytes pub live]
  rfl

theorem slicePublic (pub : Public v dst 24) (within : off+n ≤ 24) :
    Public v (dst+off) n := by
  intro i hi
  rw [Nat.add_assoc]
  exact pub _ (by omega)

theorem sliceLive (live : Readable m src 24) (within : off+n ≤ 24) :
    Readable m (src+off) n := by
  intro i hi
  rw [Nat.add_assoc]
  exact live _ (by omega)

theorem wordAt (pub : Public v dst 24) (live : Readable m src 24) {off : Nat}
    (within : off+8 ≤ 24) :
    word v (saved m src dst) (dst+off) 8 = some (scalar m (src+off) 8) := by
  rw [publicWord (slicePublic pub within) (sliceLive (available live) within), scalar, range live within]
  rfl

def Separate (dst start n : Nat) := dst+24 ≤ start ∨ start+n ≤ dst

theorem frame (disjoint : Separate dst start n) (m : Memory) (src : Nat) :
    window (saved m src dst) ⟨start,n⟩ = window m ⟨start,n⟩ := by
  apply List.ext_getElem
  · simp [window]
  · intro i hi _
    simp [window] at hi ⊢
    apply outside
    unfold Separate at disjoint
    change ¬(dst ≤ start+i ∧ start+i < dst+24)
    omega

theorem preservedBytes (disjoint : Separate dst start n) (m : Memory) (src : Nat) (v : Visible) :
    bytes v (saved m src dst) start n = bytes v m start n := by
  rw [bytes, frame disjoint, bytes]

theorem preservedWord (disjoint : Separate dst start n) (m : Memory) (src : Nat) (v : Visible) :
    word v (saved m src dst) start n = word v m start n := by
  rw [word, preservedBytes disjoint, word]

run_cmd do
  checkNativeProofAxioms ``width
  checkNativeProofAxioms ``storeInserts
  checkNativeProofAxioms ``storeEval
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``range
  checkNativeProofAxioms ``available
  checkNativeProofAxioms ``publicBytes
  checkNativeProofAxioms ``publicWord
  checkNativeProofAxioms ``slicePublic
  checkNativeProofAxioms ``sliceLive
  checkNativeProofAxioms ``wordAt
  checkNativeProofAxioms ``frame
  checkNativeProofAxioms ``preservedBytes
  checkNativeProofAxioms ``preservedWord

end NativeProof.LocalCAggregate
