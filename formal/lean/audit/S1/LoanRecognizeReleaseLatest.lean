import LoanRecognizeReleaseEarlier
import LoanRecognizeReleaseInputs
import LoanRecognizeReleaseProof17
import LoanRecognizeReleaseProof18
import LoanRecognizeReleaseProof19
import LoanRecognizeReleaseProof20
import LoanRecognizeReleaseProof21
import LoanRecognizeReleaseProof22
import LoanRecognizeReleaseProof23
import LoanRecognizeReleaseProof24
import LoanRecognizeReleaseProof25
import LoanRecognizeReleaseProof26
import LoanRecognizeReleaseProof27
import LoanRecognizeReleaseProof28
import LoanRecognizeReleaseProof29

/-! The grouped choice counter's 29 authenticated positions, the actual
replayed arithmetic and the call and frame conclusion on its own Core. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Sequence.Certificates.Link.Combined
open Makoto.S1.Bridge.LoanGoals.LoanWeights.Released
open CoreVC.Native
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def second : Stream := ⟨Third.dataOfuda,Third.input⟩
def latestShape : Shape := ⟨normal Release.fragment,3⟩

theorem latestMatch : Matched Third.packet.label second Third.manifest Third.certificates := by
  refine ⟨Third.hashOfuda,Third.hashCore,Link.checkDefinitions,Link.checkPrelude,Third.hashBase,
    Third.recomputed,Third.named,Third.encoded,Third.claimed,Third.ordered,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem latestInspection :
    inspect Third.packet.label second Third.tree Release.tree = some latestShape := by
  apply inspect_iff.mpr
  refine ⟨⟨_,authenticate_iff.mpr
    ⟨Third.ofudaBytes,Third.readManifest,_,readList.mpr Third.decoded,latestMatch⟩⟩,?_⟩
  change checkTree (Identity.pack Third.dataCore) Release.tree = some latestShape
  rw [Third.packed]
  exact Recognize.newer

theorem latestIssued : Released Third.packet.label second latestShape :=
  issued latestInspection

/-- Recover both orders of the payload used by the production base tag. -/
theorem bases {label : String} {x : Stream} {m : Identity.Manifest} {cs : List Cert}
    (ok : Linked label x m cs) :
    Identity.hash "base" (orderedPayload m (Identity.computed x.input m)) = some m.base ∧
    Identity.hash "base" (orderedPayload m (declared cs)) = some m.base := by
  have equal : orderedPayload m (Identity.listed m) = Identity.base m := by
    simp only [orderedPayload,Identity.base,Identity.listed,List.map_map]
    rfl
  obtain ⟨_,_,_,_,base,computed,_,_,files,_⟩ := ok.matched
  rw [computed,files,equal]
  exact ⟨base,base⟩

def Arithmetic :=
  ShortWire.verify 8192 sent17 Third.scalar17.weights = some () ∧
  ShortWire.verify 8192 sent18 Third.scalar18.weights = some () ∧
  ShortWire.verify 8192 sent19 Third.scalar19.weights = some () ∧
  ShortWire.verify 8192 sent20 Third.scalar20.weights = some () ∧
  ShortWire.verify 8192 sent21 Third.scalar21.weights = some () ∧
  ShortWire.verify 8192 sent22 Third.scalar22.weights = some () ∧
  ShortWire.verify 8192 sent23 Third.scalar23.weights = some () ∧
  ShortWire.verify 8192 sent24 Third.scalar24.weights = some () ∧
  ShortWire.verify 8192 sent25 Third.scalar25.weights = some () ∧
  ShortWire.verify 8192 sent26 Third.scalar26.weights = some () ∧
  ShortWire.verify 8192 sent27 Third.scalar27.weights = some () ∧
  ShortWire.verify 8192 sent28 Third.scalar28.weights = some () ∧
  ShortWire.verify 8192 sent29 Third.scalar29.weights = some ()

theorem arithmetic : Arithmetic :=
  ⟨run17,run18,run19,run20,run21,run22,run23,run24,run25,run26,run27,run28,run29⟩

open Lean in
elab "releasedCounterClaims" : term => do
  unless Third.source.length == 29 do throwError "expected 29 obligations"
  let group := fun pairs => String.intercalate " ∧\n"
    ((pairs : List (String × String)).map fun p => "(" ++ p.2 ++ ")")
  let text := "(" ++ group (Third.source.take 16) ++ ") ∧ (" ++ group (Third.source.drop 16) ++ ")"
  let .ok syntaxTree := Parser.runParserCategory (← getEnv) `term text |
    throwError "cannot parse the authenticated statements"
  Elab.Term.elabType syntaxTree

theorem statements : releasedCounterClaims :=
  ⟨Third.original,valid17,valid18,valid19,valid20,valid21,valid22,valid23,valid24,
    valid25,valid26,valid27,valid28,valid29⟩

/-- Exactly the reachable premises of the grouped-choice execution.
The two contradictory paths supply no assumption for this step. -/
theorem reachable : Release.Live :=
  ⟨valid17,valid18,valid19,valid20,valid21,valid22,valid25,valid26,valid27,valid28,valid29⟩

theorem viaReplay {q : Schema.Program}
    (read : CoreBytes.Projected Release.bytes Schema.decode q) : Release.Result q := by
  cases Release.projected.unique read
  exact ⟨statements,Lengths.Use.viaObligations statements.1,Release.linked,Release.layout,
    Release.parsed,Release.declared_count,Release.declared_step,
    Contracts.helper_safe Release.linked Release.declared_step,
    fun fit r o => Release.returns_value Release.projected reachable fit r o⟩

theorem latestComplete :
    Linked Third.packet.label second Third.manifest Third.certificates ∧
    ∀ q, CoreBytes.Projected (Identity.pack second.input.core) Schema.decode q →
      Release.Result q ∧ Verified q latestShape := by
  have parsed := readList.mpr Third.decoded
  have written := ids parsed latestMatch
  refine ⟨⟨Third.projected,latestMatch,parsed,written.1,written.2,
    distinct parsed latestMatch,position parsed latestMatch⟩,?_⟩
  obtain ⟨_,_,_,all⟩ := latestIssued.2
  intro q projected
  refine ⟨viaReplay ?_,all _ projected⟩
  change CoreBytes.Projected (Identity.pack Third.dataCore) Schema.decode q at projected
  rw [Third.packed] at projected
  exact projected

theorem accepted :
    Linked Third.packet.label second Third.manifest Third.certificates ∧
    Identity.spell Third.base = Third.manifest.base ∧ Third.manifest.base ≠ Link.manifest1.base ∧
    (∀ i : Nat, i < 16 → Third.Aligned i) ∧
    Issued 1 Third.identities Third.files ∧ Arithmetic ∧
    Release.borrower ∧ Release.scalar ∧
    ∀ q, CoreBytes.Projected (Identity.pack second.input.core) Schema.decode q →
      Release.Result q ∧ Verified q latestShape :=
  ⟨latestComplete.1,Third.rebased.1,Third.rebased.2,Third.align,Third.issued,
    arithmetic,statements.1,statements.2,latestComplete.2⟩

theorem both :
    Released Second.packet.label first earlierShape ∧
    Released Third.packet.label second latestShape :=
  ⟨earlierIssued,latestIssued⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
