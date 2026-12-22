import LoanSummaryCheck

/-! Tie the checked call summaries to a specific Core projection and the
sixteen native files. The combined variant selects the same borrower
subgraph as the mixed machine. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open NativeProof EvidenceReplay Windows Sequence Sequence.Demo
open Sequence.Certificates Sequence.Certificates.Link Lengths Lengths.Merged Fixture Example
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

inductive Kind where
  | single
  | mixed

def Kind.scope : Kind → Schema.Program → Schema.Program
  | .single,p => p
  | .mixed,p => carve p

def Kind.read : Kind → Schema.Program → Option Sequence.Graph
  | .single,p => Sequence.graph p
  | .mixed,p => Merged.graph p

def issuedAt (ticket : Ticket) (e : Expected) (b : Bytes) :=
  ticket.expected = e ∧ ticket.file = b

structure Binding (pack : Batch) (keys : Bundle Expected) (files : Bundle Bytes) : Prop where
  four : issuedAt pack.g4 keys.g4 files.g4
  five : issuedAt pack.g5 keys.g5 files.g5
  seven : issuedAt pack.g7 keys.g7 files.g7
  eleven : issuedAt pack.g11 keys.g11 files.g11
  twelve : issuedAt pack.g12 keys.g12 files.g12
  thirteen : issuedAt pack.g13 keys.g13 files.g13
  fourteen : issuedAt pack.g14 keys.g14 files.g14

structure Release (kind : Kind) (k : Nat) (raw : CoreBytes.Bytes) (p : Schema.Program)
    (keys : Bundle Expected) (files : Bundle Bytes) (pack : Batch) : Prop where
  source : CoreBytes.Projected raw Schema.decode p
  graph : kind.read p = some (series k)
  receipts : Issued k keys files
  bindings : Binding pack keys files
  sites : Calls.Certified (kind.scope p) (atIndex k) (oracle pack)
  checked : Closed (effects k) (atIndex k) (oracle pack)
  guarantees : Guarantee (effects k) (atIndex k)

variable {kind : Kind} {k : Nat} {raw : CoreBytes.Bytes} {p : Schema.Program}
  {keys : Bundle Expected} {files : Bundle Bytes} {pack : Batch}

theorem derive (source : CoreBytes.Projected raw Schema.decode p)
    (graph : kind.read p = some (series k)) (receipts : Issued k keys files)
    (bindings : Binding pack keys files)
    (sites : Calls.Certified (kind.scope p) (atIndex k) (oracle pack)) :
    Release kind k raw p keys files pack := by
  have ok := closed (Sequence.Certificates.checked receipts) pack
  exact ⟨source,graph,receipts,bindings,sites,ok,Summary.sound sites ok⟩

theorem combined : Release .mixed 1 Combined.packedCore Merged.p
    Combined.identities Combined.files Merged.batch := by
  refine derive (kind := .mixed) (k := 1) Merged.projected Merged.received Combined.issued ?_ Merged.allSites
  constructor <;> exact ⟨rfl,rfl⟩

theorem Release.projected (ok : Release kind k raw p keys files pack)
    {q : Schema.Program} (other : CoreBytes.Projected raw Schema.decode q) :
    kind.read q = some (series k) ∧ Calls.Certified (kind.scope q) (atIndex k) (oracle pack) := by
  cases ok.source.unique other
  exact ⟨ok.graph,ok.sites⟩

theorem Release.output (ok : Release kind k raw p keys files pack) (x y u v : Fixture.Row) :
    ∃ t, Result (effects k) (atIndex k) 8 (header (dispatcher 0)) (outerInput x y u v) t ∧
      t 0 = some (.array [payload x y,answer k y u v]) :=
  precise ok.guarantees x y u v

theorem combinedOutput (x y u v : Fixture.Row) :
    ∃ t, Result (effects 1) good 8 (header (dispatcher 0)) (outerInput x y u v) t ∧
      t 0 = some (.array [payload x y,updated y u v]) := by
  rw [←originalAnswer]
  exact combined.output x y u v

end Makoto.S1.Loans.Nested.Borrow.Summary
