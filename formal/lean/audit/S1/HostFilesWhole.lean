import HostFilesSource
import HostFilesMainRun
import HostFilesExpected

/-! Use the same machine and the same decoded program at all three
    function indices. Source assertions and the typed result in the
    entry proof imply the public result type for either nullary body. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesCover
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {i : Nat}
  {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {b : Raw.Budget} {fuel : Nat} {limit : Bool}

private theorem byte [Meaning]
    (sat : Machine.VC.satisfies p i [] input obs w b fuel limit FilesRows.result) :
    Machine.VC.satisfies p i [] input obs w b fuel limit
      (fun _ _ _ _ _ v => IntegerEntry.integer .U8 v) := by
  obtain ⟨depth,f,z,s,found,start,prep,runs⟩ := sat
  refine ⟨depth,f,z,s,found,start,prep,fun rs => ?_⟩
  specialize runs rs
  dsimp only at runs ⊢
  split at runs
  · exact runs
  · exact ⟨runs.1,runs.2.2⟩

theorem files (bundle : FilesRows.Bundle p) :
    Runs p 6 [] (IntegerEntry.integer .U8) := by
  obtain ⟨f,code,rows,reader⟩ := bundle.caller
  let steps := Sequence.allowance 2 code
  apply bounded (depth := 2) (steps := steps) (fuel := 10*steps+4) (by decide)
  intro input obs w b positive limit n enough
  let base : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  letI := HostQuestions.Fixed.extend p obs base
  exact byte (FilesRows.runs bundle reader base obs input w b positive limit n enough)

theorem main (runs : FilesMainRows.Correct p) :
    Runs p 7 [] (IntegerEntry.integer .U8) := by
  apply bounded (depth := 3) (steps := 3298) (fuel := 32984) (by decide)
  intro input obs w b positive limit n enough
  let base : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  letI := HostQuestions.Fixed.extend p obs base
  exact byte (runs base obs input w b positive limit n enough)

def verifyBytes (bs : List UInt8) : Bool :=
  (WindowRows.decode bs).any fun p =>
    (FilesMainRows.verify p && FilesMainRows.schedule p) && verify p && FilesRows.Expected.check p

theorem uniform {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Cover p ∧ FilesMainRows.Bundle p ∧
      FilesRows.Expected.check p = true ∧ Uniform p (spec FilesRows.Expected.expectedResult) := by
  obtain ⟨p,read,checks⟩ := (Option.any_eq_true ..).mp ok
  simp only [Bool.and_eq_true] at checks
  obtain ⟨⟨⟨program,schedule⟩,covered⟩,signature⟩ := checks
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  have unique := uniqueAt decoded
  have bundle := FilesMainRows.verified program
  obtain ⟨_,_,_,entry⟩ := bundle.caller
  obtain ⟨_,_,_,mid⟩ := bundle.files.caller
  have correct := FilesMainRows.runs bundle entry mid schedule
  have coverage := verified covered
  refine ⟨p,unique,coverage,bundle,signature,certified coverage ?_ (files bundle.files) (main correct)⟩
  intro f idx args typed
  exact bounded (depth := 1) (steps := 2) (fuel := 24) (by decide)
    (FilesRows.Expected.runs bundle.files signature idx typed)

theorem packageCorrect {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Cover p ∧ FilesMainRows.Bundle p ∧
      whole Machine.VC.satisfies p (spec FilesRows.Expected.expectedResult) ∧
      ∀ [m : Meaning], Uniform p (@sourceSpec m) ∧ whole Machine.VC.satisfies p (@sourceSpec m) := by
  obtain ⟨p,unique,cover,bundle,checked,runs⟩ := uniform ok
  refine ⟨p,unique,cover,bundle,runs.whole,?_⟩
  intro m
  have yes := sourceCorrect cover checked runs
  exact ⟨yes,yes.whole⟩

#print axioms uniform
#print axioms packageCorrect
#print axioms files
#print axioms main
end Makoto.S1.HostLive.StaticFlow.FilesCover
