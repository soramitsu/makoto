import BorrowCertPosition
import BorrowCertSerialize

/-! A rebase must preserve every decoded witness field except the ordered
release base. Recheck both the verifier-selected route (including field
slices) and its actual signed host calls. The final eight manifest rows
contribute to this base but are outside this sixteen-receipt judgment. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open NativeProof EvidenceReplay Windows CoreJson FieldSlice
set_option autoImplicit false

def receive (j : J) : Option Identity.Manifest := do
  guard (count j "ofuda" = some 1 ∧ text j "edition" = some "2027" ∧ text j "stage" = some "S0")
  guard (← array j "assumptions").isEmpty
  guard (← array j ("par" ++ "tial")).isEmpty
  let stats ← CoreJson.field j "summary"
  guard (count stats "proved" = some 24 ∧ count stats "total" = some 24 ∧
    count stats "assumed" = some 0 ∧ count stats "open" = some 0)
  let tool ← CoreJson.field j "toolchain"
  let build ← text tool "build"
  let checker ← CoreJson.field tool "kernel"
  guard (count tool "ukehi_rules" = some 2 ∧ text tool "saniwa_profile" = some EvidenceSource.profile4 ∧
    text checker "build" = some build ∧ text checker "name" = some "makoto-linear" ∧
    text checker "version" = some "4")
  let rows ← (← array j "obligations").mapM row
  guard (rows.length = 24)
  return ⟨← text j "core",← text j "definitions",← text tool "prelude",
          build,← text j "base",rows⟩

inductive Site where
  | ordinary (leaf : Leaf)
  | slice (second : Bool)

def Site.mode : Site → EvidencePreparation.Mode
  | .ordinary _ => .original
  | .slice _ => .field_slice

def Site.rebuild (c : Cert) : Site → Option (List Matrix)
  | .ordinary leaf => regen route leaf c
  | .slice second => regen sliceRoute (some (5,Bounds.branches second 6)) c

def Site.execute (c : Cert) : Site → Option Unit
  | .ordinary leaf => run route leaf c
  | .slice second => run sliceRoute (some (5,Bounds.branches second 6)) c

structure Observation where
  previous : Cert
  site : Site
  signedRows : List Matrix
  calls : List HostMatrixSource.Dispatch

def Observation.current (o : Observation) (e : Expected) : Cert :=
  { o.previous with toExpected := e }

structure Rebased (base : Bytes) (old file : Bytes) (e : Expected) (o : Observation) : Prop where
  before : EvidenceRead.read old = some o.previous
  identity : e = { o.previous.toExpected with base }
  after : EvidenceRead.read file = some (o.current e)
  encoded : EvidenceWire.canonical (o.current e) = some file
  selected : EvidencePreparation.select EvidenceSource.profile4 e.profile o.previous.prepared =
    some o.site.mode
  matrices : o.site.rebuild (o.current e) = some o.signedRows
  calls : (o.signedRows.zip o.previous.weights).map (fun (m,w) =>
    HostMatrixSource.build m w) = o.calls
  executed : o.site.execute (o.current e) = some ()

variable {base old file : Bytes} {e : Expected} {o : Observation}

theorem Rebased.ordinary (ok : Rebased base old file e o) {leaf : Leaf}
    (mode : o.site = .ordinary leaf) : replay leaf e file = some () := by
  apply leafAccepted (c := o.current e) ok.after ok.encoded
  · have chosen := ok.selected
    rw [mode] at chosen
    exact chosen
  · have runs := ok.executed
    rw [mode] at runs
    exact runs

theorem Rebased.slice (ok : Rebased base old file e o) {second : Bool}
    (mode : o.site = .slice second) : Receipt.replay second kernel e file = some () := by
  apply sliceAccepted (c := o.current e) ok.after ok.encoded
  · have chosen := ok.selected
    rw [mode] at chosen
    exact chosen
  · have runs := ok.executed
    rw [mode] at runs
    exact runs

theorem Rebased.shared (ok : Rebased base old file e o) :
    o.site.rebuild o.previous = some o.signedRows ∧
    EvidenceRead.read file = some { o.previous with base } ∧
    (o.signedRows.zip o.previous.weights).all (fun (m,w) =>
      MixedReceipt.invoke kernel 2048 m w) = true := by
  have same : o.current e = { o.previous with base } := by rw [ok.identity]; rfl
  refine ⟨?_,ok.after.trans (congrArg some same),?_⟩
  · have rows := ok.matrices
    cases site : o.site <;> rw [site] at rows <;> exact rows
  · have runs := ok.executed
    have rows := ok.matrices
    cases site : o.site <;> rw [site] at rows runs <;>
      simp only [Site.rebuild] at rows <;>
      simp only [Site.execute,run,rows,bind,Option.bind,guard] at runs <;>
      split at runs <;> first | contradiction | split at runs <;> first | assumption | contradiction

theorem Rebased.distinct (ok : Rebased base old file e o) (different : base ≠ o.previous.base) :
    old ≠ file := by
  intro equal
  have before := ok.before
  rw [equal,ok.shared.2.1] at before
  exact different (congrArg (fun c : Cert => c.base) (Option.some.inj before))

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
