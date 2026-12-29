import HostVectorRun
import HostCryptoSpecs
import HostCryptoExamples

/-! A single accepted Core supplies the actual table, every body proof,
    the example declarations and the intrinsic refinement questions. -/
namespace Makoto.S1.HostLive.StaticFlow.CryptoRun
open Schema Raw Full Goal Machine.VC Sequence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program}

def verify (p : Schema.Program) :=
  CryptoExamples.verify p && CryptoSpecs.verify p && CryptoCover.verify p &&
    SignRows.schedule p && schedule p

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem valid [base : Meaning] (ok : verify p = true) : CryptoCover.Uniform p := by
  simp only [verify,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨tables,_⟩,cover⟩,timing⟩,paths⟩ := ok
  have examples := CryptoExamples.verified tables
  have vectors := examples.vectors
  have signatures := examples.sign
  have covered := CryptoCover.verified cover
  obtain ⟨f,code,rows,five⟩ := vectors.vectors
  obtain ⟨e,mainBody,_,eight⟩ := vectors.main
  obtain ⟨g,body,gs,six⟩ := signatures.caller
  obtain ⟨k,h,qs,leaf⟩ := signatures.leaf
  obtain ⟨_,fD⟩ := covered.vectors
  have eq := fD.fn
  rw [five.fn] at eq
  cases eq
  obtain ⟨_,gD⟩ := covered.sign
  have eq := gD.fn
  rw [six.fn] at eq
  cases eq
  obtain ⟨_,eD⟩ := covered.main
  have eq := eD.fn
  rw [eight.fn] at eq
  cases eq
  obtain ⟨_,kD⟩ := covered.signPrefix
  have eq := kD.fn
  rw [leaf.fn] at eq
  cases eq
  have steps := paths
  simp only [schedule,eight.fn,eight.body,five.fn,five.body,Option.any_some,Bool.and_eq_true,
    beq_iff_eq] at steps
  obtain ⟨⟨⟨mainChain,_⟩,⟨vecChain,_⟩,_⟩,_⟩ := steps
  apply CryptoCover.certified covered
  · apply fromChild (cost := 57) five (by simp [slots]) fD.direct vecChain
      six.fn gD.ordinary six.params six.body
    intro obs b depth
    letI := HostQuestions.Fixed.extend p obs base
    exact signChild vectors.selected six timing paths signatures depth
      (HostQuestions.Fixed.extendAgrees p obs base)
  · intro x _ idx _ args good _
    rw [six.fn] at idx
    cases idx
    have nil : args = [] := List.length_eq_zero_iff.mp (by rw [good.count,six.params]; rfl)
    subst args
    refine ⟨2,57,574,by decide,?_⟩
    intro input obs w b depth limit n enough
    have sat := SignRows.runs signatures six timing base obs input w b depth limit n enough
    apply Wrapper.consequence six.fn sat
    exact fun _ _ _ _ post => SignRows.post gD.direct post.1
  · intro x _ idx _ args good pre
    rw [leaf.fn] at idx
    cases idx
    refine ⟨1,2,24,by decide,?_⟩
    intro input obs w b depth limit n enough
    exact SignRows.uniformWrapper six.selected leaf kD.direct good pre input obs w b depth limit n
      (fun total => (enough total).2)
  · apply fromChild (cost := 986) eight (by simp [slots]) eD.direct mainChain
      five.fn fD.ordinary five.params five.body
    intro obs b depth
    letI := HostQuestions.Fixed.extend p obs base
    have agree := HostQuestions.Fixed.extendAgrees p obs base
    exact vectorsChild five paths six.fn gD.ordinary six.params six.body depth agree
      (signChild vectors.selected six timing paths signatures depth agree)

theorem certified {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ CryptoCover.Cover p ∧
      CryptoExamples.Bundle p ∧ CryptoSpecs.Bundle p ∧
      ∀ [m : Meaning], @CryptoCover.Uniform m p ∧
        Machine.VC.whole Machine.VC.satisfies p (@CryptoCover.spec m) := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  have proofs := pass
  simp only [verify,Bool.and_eq_true] at proofs
  obtain ⟨⟨⟨⟨tables,specs⟩,cover⟩,_⟩,_⟩ := proofs
  refine ⟨p,uniqueAt decoded,CryptoCover.verified cover,CryptoExamples.verified tables,
    CryptoSpecs.verified specs,?_⟩
  intro m
  exact ⟨valid pass,(valid pass).whole⟩

#print axioms valid
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.CryptoRun
