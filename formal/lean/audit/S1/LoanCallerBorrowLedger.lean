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

/-- Reconstruct the complete ordered list, including all checks of the
borrowed fields and the unreachable grouped branch. -/
def inventory (t : Index) (gate : Bool) := claims ++ sourceClaims t.plan gate

theorem together {items : List Claim} (valid : ∀ a, a ∈ items → a.proposition) :
    All items := by
  induction items with
  | nil => trivial
  | cons a xs ih =>
    have first := valid a List.mem_cons_self
    have remaining := ih (fun b h => valid b (List.mem_cons_of_mem _ h))
    cases xs with
    | nil => exact first
    | cons _ _ => exact ⟨first,remaining⟩

variable {label : String} {t : Index} {p : Schema.Program}
  {report : Report} {gate : Bool}

theorem statements (ok : Caller.Verified label t p report gate)
    (head : t.stream.input.statements.take 16 = claims.map Claim.pair) :
    t.stream.input.statements = (inventory t gate).map Claim.pair := by
  have count := ok.count
  have length : t.stream.input.statements.length = t.manifest.rows.length := by
    simpa [Recognize.Issuance.names] using congrArg List.length ok.step.index.linked.declarations
  apply List.ext_getElem
  · simp only [inventory,List.length_map,List.length_append,exactCount,sourceClaims,
      List.length_cons,List.length_nil]
    omega
  intro i lo hi
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem lo,← List.getElem?_eq_getElem hi,inventory,List.map_append]
  by_cases earlier : i < 16
  · have small : i < (claims.map Claim.pair).length := by simpa only [List.length_map,exactCount] using earlier
    rw [List.getElem?_append_left small,←head,List.getElem?_take_of_lt earlier]
  have start : (claims.map Claim.pair).length ≤ i := by simp only [List.length_map,exactCount]; omega
  rw [List.getElem?_append_right start,List.length_map,exactCount,List.getElem?_map,
    sourceClaims]
  rcases cover ok i (by omega) (by omega) with ⟨r,rule,proof⟩|⟨last,proof⟩|⟨last,proof⟩
  · have bound : i - 16 < (rules gate).length := (List.getElem?_eq_some_iff.mp rule).choose
    rw [List.getElem?_append_left (by rw [List.length_map]; exact bound),List.getElem?_map,rule]
    exact proof.2.1
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega),List.length_map,
        show i - 16 - (rules gate).length = 0 by omega]
    exact proof.2.1
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega),List.length_map,
        show i - 16 - (rules gate).length = 1 by omega]
    exact proof.2.1

theorem complete (ok : Caller.Verified label t p report gate)
    (head : t.stream.input.statements.take 16 = claims.map Claim.pair)
    (borrowed : Sequence.Claims.Obligations 1) :
    Recorded t (inventory t gate) :=
  record ok.step.index (statements ok head)
    ⟨originalType.symm ▸ borrowed,together (statementTruth ok)⟩

#print axioms statements
#print axioms complete
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
