import LoanCallerBytes
import LoanCallerCharge27_17
import LoanCallerCharge27_19
import LoanCallerCharge27_21
import LoanCallerCharge27_23
import LoanCallerCharge27_25
import LoanCallerCharge29_17
import LoanCallerCharge29_19
import LoanCallerCharge29_21
import LoanCallerCharge29_23
import LoanCallerCharge29_25
import LoanCallerCharge29_27

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

open Sequence.Certificates.Link.Combined

/-- Every suffix position has its authenticated statement, canonical wire
file, successful verification and proved formula. The caller and helper
regions meet exactly at the first helper position. -/
def Covers (b : Bool) (t : Index) : Prop :=
  ∀ i, 16 ≤ i → i < t.manifest.rows.length →
    (∃ r, (rules b)[i-16]? = some r ∧ Witness r t i) ∨
    (i + 2 = t.manifest.rows.length ∧ Step.Witness .overflow t i) ∨
    (i + 1 = t.manifest.rows.length ∧ Step.Witness .result t i)

theorem cover {label : String} {p : Schema.Program} {report : Report}
    {b : Bool} {t : Index} (ok : Verified label t p report b) : Covers b t := by
  intro i lo hi
  by_cases first : i + 2 = t.manifest.rows.length
  · have h : t.manifest.rows.length-2 = i := by omega
    exact .inr (.inl ⟨first,h ▸ ok.step.subtraction⟩)
  by_cases last : i + 1 = t.manifest.rows.length
  · have h : t.manifest.rows.length-1 = i := by omega
    exact .inr (.inr ⟨last,h ▸ ok.step.returned⟩)
  have count := ok.count
  have bound : i - 16 < (rules b).length := by omega
  let r := (rules b)[i-16]
  have found : (rules b)[i-16]? = some r := List.getElem?_eq_getElem bound
  exact .inl ⟨r,found,ok.caller r i (List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo,found⟩)⟩

theorem suffix {label : String} {x : Stream} {report : Report}
    (ok : read label x = some report) :
    ∃ t : Index, t.stream = x ∧ ∃ p b,
      CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p ∧
      Verified label t p report b ∧ Covers b t := by
  obtain ⟨t,h,_,_,p,b,projected,valid⟩ := bytes ok
  have checked := (valid p projected).2
  exact ⟨t,h,p,b,projected,checked,cover checked⟩

#print axioms cover
#print axioms suffix

def Batch (t : Index) (rs : List Rule) (i : Nat) :=
  ((rs.zipIdx i).all (fun ri => decide (Charge ri.1 t.stream t.plan ri.2))) = true

theorem precedes {t : Index} {rs : List Rule} {r : Rule} {i : Nat}
    (now : Charge r t.stream t.plan i) (later : Batch t rs (i+1)) :
    Batch t (r::rs) i := by
  simp only [Batch,List.zipIdx_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨now,later⟩

theorem run27 : inspect Second.packet.label firstTable.stream Second.tree Nested.tree =
    some earlier := by
  apply Caller.inspect_iff.mpr
  refine ⟨Step.run27,Second.manifest,program,fromEarlier,false,Recognize.Issuance.header,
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

theorem run29 : inspect Third.packet.label latestTable.stream Third.tree Release.tree =
    some newer := by
  apply Caller.inspect_iff.mpr
  refine ⟨Step.run29,Third.manifest,Release.actual,fromLatest,true,Third.readManifest,
    Release.received,latestPlan,?_,?_,?_⟩
  · core_refl
  · decide +kernel
  · change Batch latestTable (rules true) 16
    refine precedes (t := latestTable) row29_17.1 ?_
    refine precedes (t := latestTable) row29_18.1 ?_
    refine precedes (t := latestTable) row29_19.1 ?_
    refine precedes (t := latestTable) row29_20.1 ?_
    refine precedes (t := latestTable) row29_21.1 ?_
    refine precedes (t := latestTable) row29_22.1 ?_
    refine precedes (t := latestTable) row29_23.1 ?_
    refine precedes (t := latestTable) row29_24.1 ?_
    refine precedes (t := latestTable) row29_25.1 ?_
    refine precedes (t := latestTable) row29_26.1 ?_
    refine precedes (t := latestTable) row29_27.1 ?_
    rfl

/-- Compare syntax, identity and proposition at every scalar position,
including both unreachable paths. This comparison is independent of
the soundness proof from the actual arithmetic checks. -/
def sourceClaims (plan : Plan) (b : Bool) : List Claim :=
  (rules b).map (fun r => Claim.mk (site plan r).id (generated r).statement (Form r)) ++
    ([Step.Rule.overflow,Step.Rule.result].map fun r =>
      Claim.mk (Step.expectedRow plan r).id (Step.generated r).statement (Step.Form r))

theorem statementTruth {label : String} {p : Schema.Program} {report : Report}
    {b : Bool} {t : Index} (ok : Verified label t p report b) :
    ∀ a, a ∈ sourceClaims t.plan b → a.proposition := by
  intro a h
  unfold sourceClaims at h
  rcases List.mem_append.mp h with left|right
  · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp left
    exact conclusion ok.caller r mem
  · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp right
    rcases List.mem_cons.mp mem with rfl|last
    · exact ok.step.subtraction.2.2.2.1
    · cases List.mem_singleton.mp last
      exact ok.step.returned.2.2.2.1

theorem projectedTruth {label : String} {p : Schema.Program} {report : Report}
    {b : Bool} {plan : Plan} {x : Stream} (ok : Bound label x report)
    (projected : CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p)
    (built : compile p report.shape = some plan) (shape : origin p = some b) :
    ∀ a, a ∈ sourceClaims plan b → a.proposition := by
  obtain ⟨t,_,_,_,_,_,_,valid⟩ := ok
  have h := (valid p projected).2
  rw [Option.some.inj (built.symm.trans h.step.index.plan),
      Option.some.inj (shape.symm.trans h.source)]
  exact statementTruth h

theorem alignment :
    sourceClaims firstTable.plan false = scalar27 ∧
    sourceClaims latestTable.plan true = scalar29 := by
  constructor <;> core_refl

#print axioms alignment

theorem releases : Bound Second.packet.label firstTable.stream earlier ∧
    Bound Third.packet.label latestTable.stream newer := ⟨original run27, original run29⟩

theorem published : (∀ a, a ∈ scalar27 → a.proposition) ∧ (∀ a, a ∈ scalar29 → a.proposition) := by
  rw [← alignment.1, ← alignment.2]
  exact ⟨projectedTruth releases.1 direct27 olderPlan (by core_refl),
    projectedTruth releases.2 direct29 latestPlan (by core_refl)⟩

#print axioms statementTruth
#print axioms projectedTruth
#print axioms published
#print axioms run27
#print axioms run29
#print axioms releases
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
