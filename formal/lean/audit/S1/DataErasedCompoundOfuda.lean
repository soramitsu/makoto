import CoreVCNativeSHA
import HostFlowDynamicOfuda

/-! Read canonical Windows Ofuda 1 bytes, including the rules-2 profile,
    empty assumption ledger, target, ordered goals and tool labels. Compute
    the tagged digests on the supplied bytes. Build is the toolchain label
    in the Ofuda, not a claim about the executable installed on a machine. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Release
open NativeProof EvidenceReplay EvidenceWire CoreJson CoreVC.Native
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000

structure Input where
  core : Bytes
  ofuda : Bytes
  prelude : Bytes
  files : List Bytes

structure Ledger where
  header : Ofuda.Header
  core : Bytes
  prelude : Bytes
  definitions : Bytes
  build : Bytes

private def readDigest (j : J) (key : String) : Option Bytes := do
  let .str s ← field j key | none
  EvidenceRead.digest (.str s)

def project (j : J) : Option Ledger := do
  let h ← Ofuda.project j
  guard (h.profile = "makoto-linear/4")
  let tools ← field j "toolchain"
  let build ← readDigest tools "build"
  let kernel ← field tools "kernel"
  guard (build = (← readDigest kernel "build"))
  return ⟨h,← readDigest j "core",← readDigest tools "prelude",← readDigest j "definitions",build⟩

def decode (file : Bytes) : Option Ledger := do
  let j ← Raw.jsonAt (file.length+1) file
  guard (Windows.CoreBytes.encode (file.length+1) j = some (packed 24 file))
  project j

abbrev Represents (file : Bytes) := Windows.CoreBytes.Projected (Raw.pack file) project

theorem unique {file : Bytes} {h : Ledger} (ok : decode file = some h) :
    (∀ other, Represents file other ↔ other = h) ∧
    (∀ other, Ofuda.Represents file other ↔ other = h.header) ∧
    h.header.profile = "makoto-linear/4" := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,packedEq] at ok
  obtain ⟨j,_,_,enc,read⟩ := ok
  have hit : Represents file h := ⟨file.length+1,j,enc,read⟩
  refine ⟨fun _ => ⟨fun other => other.unique hit,fun e => e.symm ▸ hit⟩,?_⟩
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨a,head,_,profile,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := read
  have old : Ofuda.Represents file a := ⟨file.length+1,j,enc,head⟩
  exact ⟨fun _ => ⟨fun other => other.unique old,fun e => e.symm ▸ old⟩,profile⟩

def utf8 (s : String) := s.toUTF8.data.toList

/-- The definitions block for cores without user types, constants or specification functions. -/
def definitions := utf8
  "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n"

def goalBytes (h : Ledger) (s : String) := utf8 (obj [
  member "definitions" (hashString h.definitions),member "prelude" (hashString h.prelude),
  member "rules" "2",member "statement" (quoted s)])

def baseBytes (h : Ledger) := utf8 (obj [
  member "definitions" (hashString h.definitions),
  member "goals" (array (h.header.entries.map fun e => array [quoted e.id,hashString e.goal])),
  member "kernel" (hashString h.build),member "prelude" (hashString h.prelude),
  member "support" "[]"])

abbrev Bound (x : Input) (h : Ledger) : Prop :=
  SHA256.tagged "core" x.core = some h.core ∧
  SHA256.tagged "prelude" x.prelude = some h.prelude ∧
  SHA256.tagged "definitions" definitions = some h.definitions ∧
  SHA256.tagged "base" (baseBytes h) = some h.header.base ∧
  (h.header.entries.map (·.id)).Nodup ∧
  (h.header.entries.map (·.evidence)).Nodup ∧
  x.files.map (SHA256.tagged "evidence") = h.header.entries.map (fun e => some e.evidence) ∧
  (x.files.mapM EvidenceRead.read).map (List.map Cert.toExpected) =
    some (h.header.entries.map h.header.ask)

def authenticate (x : Input) : Option Ledger := do
  let h ← decode x.ofuda
  guard (Bound x h)
  return h

theorem authenticated {x : Input} {h : Ledger} :
    authenticate x = some h ↔ decode x.ofuda = some h ∧ Bound x h := by
  simp only [authenticate,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,read,_,bound,rfl⟩
    exact ⟨read,bound⟩
  · rintro ⟨read,bound⟩
    exact ⟨h,read,(),bound,rfl⟩

#print axioms unique
#print axioms authenticated
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Release
