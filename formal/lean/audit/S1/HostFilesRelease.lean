import HostFilesWhole
import HostFilesExamples

/-! A single check covers the executable body table and both declaration
    examples. All conclusions refer to the same uniquely decoded Core. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesRelease
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000

def verify (bs : List UInt8) :=
  (WindowRows.decode bs).any fun p =>
    FilesExamples.verify p && FilesMainRows.schedule p && FilesCover.verify p

theorem checks {bs : List UInt8} (ok : verify bs = true) :
    FilesCover.verifyBytes bs = true ∧ FilesExamples.verifyBytes bs = true := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  simp only [FilesExamples.verify,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨⟨main,expected⟩,examples⟩,schedule⟩,cover⟩ := yes
  simp only [FilesCover.verifyBytes,FilesExamples.verifyBytes,read,Option.any_some,
    FilesExamples.verify,Bool.and_eq_true]
  exact ⟨⟨⟨⟨main,schedule⟩,cover⟩,expected⟩,⟨main,expected⟩,examples⟩

theorem certified {bs : List UInt8} (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ FilesCover.Cover p ∧ FilesExamples.Bundle p ∧
      whole satisfies p (FilesCover.spec FilesRows.Expected.expectedResult) ∧
      ∀ [m : Meaning], FilesCover.Uniform p (@FilesCover.sourceSpec m) ∧
        whole satisfies p (@FilesCover.sourceSpec m) := by
  obtain ⟨run,decls⟩ := checks ok
  obtain ⟨p,unique,cover,_,values,contracts⟩ := FilesCover.packageCorrect run
  obtain ⟨q,read,_,examples⟩ := FilesExamples.checked decls
  have same : q = p := (unique q).mp (Raw.represents read)
  subst q
  exact ⟨p,unique,cover,examples,values,contracts⟩

#print axioms checks
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.FilesRelease
