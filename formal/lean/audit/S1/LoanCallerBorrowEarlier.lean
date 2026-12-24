import LoanCallerBorrowReader

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

/- Second.bound includes proofs of the old inventory, although only
its receipt fields are needed at this point. Build the authentication
result directly from the individual field equations. -/

theorem earlierReceipt :
    Matched Second.packet.label Recognize.Issuance.first Second.manifest Second.certificates := by
  refine ⟨Second.hashOfuda,Second.hashCore,Link.checkDefinitions,Link.checkPrelude,
    Second.hashBase,Second.recomputed,Second.named,Second.encoded,Second.claimed,
    Second.ordered,?_,?_,?_⟩
  · change (Second.certificates.map (fun c =>
        EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared)).all allowed = true
    rw [Second.profiles]
    rfl
  · decide +kernel
  · decide +kernel

theorem earlierLedger :
    Receipt.inspect Second.packet.label firstTable.stream Second.tree Nested.tree =
      some earlier := by
  have auth : authenticate Second.packet.label firstTable.stream Second.tree = some Second.manifest :=
    authenticate_iff.mpr
      ⟨Second.ofudaBytes,Recognize.Issuance.header,_,readList.mpr Second.decoded,earlierReceipt⟩
  apply Receipt.inspect_iff.mpr
  exact ⟨Second.manifest,program,fromEarlier,auth,
    by change LoopCheck.checkTree (Identity.pack Second.dataCore) Nested.tree = some earlier
       rw [Second.packed]
       exact LoopCheck.old_ok,
    Nested.decoded,olderPlan,olderAlignment⟩

theorem helperFile {x : Stream} {i : Nat} {r : Step.Rule} {file : Bytes} {c : Cert}
    (atFile : x.input.evidence[i]? = some file) (decoded : EvidenceRead.read file = some c)
    (ok : (c.profile == "makoto-linear/4" && !c.prepared && decide (c.translation = .direct)
       && c.parts.isEmpty && c.cuts.isEmpty && c.steps.isEmpty) = true)
    (limit : c.weights.all (fun v => v.all (fun w => w.toNat < 2^63)) = true)
    (arithmetic : ShortWire.verify 8192 (Step.sent r) c.weights = some ()) :
    Step.checkWeights r x i = some () := by
  simp only [Step.checkWeights,atFile,decoded,ok,limit,guard,ite_true,pure,bind,
    Option.bind,arithmetic]

theorem earlierHelper :
    Step.inspect Second.packet.label firstTable.stream Second.tree Nested.tree =
      some earlier := by
  apply Step.inspect_iff.mpr
  refine ⟨earlierLedger,Second.manifest,program,fromEarlier,Recognize.Issuance.header,
    Nested.decoded,olderPlan,?_,?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · core_refl
  · core_refl
  · exact Contracts.step_spec
  · decide +kernel
  · core_refl
  · core_refl
  · exact helperFile (file := Second.file26) rfl Second.decoded26 rfl (by decide +kernel)
      Makoto.S1.Bridge.LoanGoals.LoanWeights.run26
  · core_refl
  · core_refl
  · exact helperFile (file := Second.file27) rfl Second.decoded27 rfl (by decide +kernel)
      Makoto.S1.Bridge.LoanGoals.LoanWeights.run27

theorem earlierScalar :
    Caller.inspect Second.packet.label firstTable.stream Second.tree Nested.tree =
      some earlier := by
  apply Caller.inspect_iff.mpr
  refine ⟨earlierHelper,Second.manifest,program,fromEarlier,false,Recognize.Issuance.header,
    Nested.decoded,olderPlan,?_,?_,?_⟩
  · core_refl
  · decide +kernel
  · change Batch firstTable (rules false) 16
    refine precedes (t := firstTable) row27_17.1 ?_
    refine precedes (t := firstTable) row27_18.1 ?_
    refine precedes (t := firstTable) row27_19.1 ?_
    refine precedes (t := firstTable) row27_20.1 ?_
    refine precedes (t := firstTable) row27_21.1 ?_
    refine precedes (t := firstTable) row27_22.1 ?_
    refine precedes (t := firstTable) row27_23.1 ?_
    refine precedes (t := firstTable) row27_24.1 ?_
    refine precedes (t := firstTable) row27_25.1 ?_
    rfl

#print axioms earlierReceipt
#print axioms earlierScalar
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
