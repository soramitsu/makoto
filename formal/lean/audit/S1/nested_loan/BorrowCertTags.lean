import BorrowCertIdentity

/-! Ordered correspondence between the actual certificate files,
their full tagged labels and the release record that proves the 16 claims.
No injectivity or collision-resistance premise is needed. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Tags
open NativeProof EvidenceReplay
open Makoto.S1.CoreVC.Native.SHA256

def label (name : String) := some ("sha256:" ++ name)

def Named (files : Bundle Bytes) (names : List String) :=
  (Identity.ordered files).map (Identity.hash "evidence") = names.map label

theorem position {files : Bundle Bytes} {names : List String}
    (ok : Named files names) {i : Nat} {bytes : Bytes} {name : String}
    (raw : (Identity.ordered files)[i]? = some bytes) (key : names[i]? = some name) :
    ∃ digest, tagged "evidence" bytes = some digest ∧ digest.length = 32 ∧
      EvidenceDigest.spelling digest = "sha256:" ++ name := by
  unfold Named at ok
  have atIndex := congrArg (fun xs => xs[i]?) ok
  simp only [List.getElem?_map,raw,key,Option.map_some,Option.some.injEq,
    Identity.hash,label] at atIndex
  cases got : tagged "evidence" bytes with
  | none => rw [got] at atIndex; contradiction
  | some digest =>
    refine ⟨digest,rfl,(size got).2,?_⟩
    simpa [got] using atIndex

theorem count {files : Bundle Bytes} {names : List String} (ok : Named files names) :
    names.length = 16 := by
  unfold Named at ok
  have same := congrArg List.length ok
  simpa [Identity.ordered] using same.symm

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Tags
