import CoreVCNativeSHA
import HostFlowDynamicOfudaPair

/-! Recompute the Core, base and ordered evidence labels from the Windows
    release bytes. The tool build, prelude, definitions and goal digests
    are fields of the canonical packet. Executable identity, the definitions
    printer and operator approval are separate checks. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
open NativeProof EvidenceReplay EvidenceWire CoreJson CoreVC.Native
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Ledger where
  header : Ofuda.Header
  core : Bytes
  prelude : Bytes
  definitions : Bytes
  build : Bytes

def digestAt (j : J) (name : String) : Option Bytes := do
  let .str s ← field j name | none
  EvidenceRead.digest (.str s)

def project (j : J) : Option Ledger := do
  let h ← Ofuda.project j
  let tools ← field j "toolchain"
  let build ← digestAt tools "build"
  let kernel ← field tools "kernel"
  guard (build = (← digestAt kernel "build"))
  return ⟨h,← digestAt j "core",← digestAt tools "prelude",← digestAt j "definitions",build⟩

def decode (file : Bytes) : Option Ledger := do
  let j ← Raw.jsonAt (file.length+1) file
  guard (Windows.CoreBytes.encode (file.length+1) j = some (packed 24 file))
  project j

abbrev Represents (file : Bytes) := Windows.CoreBytes.Projected (Raw.pack file) project

variable {file : Bytes} {h : Ledger} {j : J}

theorem fields (ok : project j = some h) :
    Ofuda.project j = some h.header ∧ digestAt j "core" = some h.core ∧
    digestAt j "definitions" = some h.definitions ∧
    ∃ tools kernel, field j "toolchain" = some tools ∧ field tools "kernel" = some kernel ∧
      digestAt tools "prelude" = some h.prelude ∧ digestAt tools "build" = some h.build ∧
      digestAt kernel "build" = some h.build := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,head,tools,tc,_,build,kernel,kn,_,kb,_,rfl,_,core,_,prelude,_,defs,rfl⟩ := ok
  exact ⟨head,core,defs,tools,kernel,tc,kn,prelude,build,kb⟩

theorem unique (ok : decode file = some h) :
    (∀ other, Represents file other ↔ other = h) ∧
    (∀ other, Ofuda.Represents file other ↔ other = h.header) ∧
    Ofuda.decode file = some h.header := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded] at ok
  obtain ⟨j,tree,_,enc,read⟩ := ok
  have hit : Represents file h := ⟨file.length+1,j,by rwa [packedEq] at enc,read⟩
  have old : Ofuda.decode file = some h.header := by
    simp only [Ofuda.decode,tree,enc,guard,if_true,pure,bind,Option.bind]
    exact (fields read).1
  exact ⟨fun other => ⟨fun a => a.unique hit,fun e => e.symm ▸ hit⟩,Ofuda.unique old,old⟩

/-- Both Windows rule families use the same ordered base record. -/
def baseBytes (h : Ledger) : Bytes := (obj [
  EvidenceWire.member "definitions" (hashString h.definitions),
  EvidenceWire.member "goals" (array (h.header.entries.map fun e => array [quoted e.id,hashString e.goal])),
  EvidenceWire.member "kernel" (hashString h.build),EvidenceWire.member "prelude" (hashString h.prelude),
  EvidenceWire.member "support" "[]"]).toUTF8.data.toList

abbrev Index (key : Bytes) (files : List Bytes) (h : Ledger) : Prop :=
  key = h.core ∧ SHA256.tagged "base" (baseBytes h) = some h.header.base ∧
  h.header.entries ≠ [] ∧ (h.header.entries.map (·.id)).Nodup ∧
  (h.header.entries.map (·.evidence)).Nodup ∧
  files.map (SHA256.tagged "evidence") = h.header.entries.map (fun e => some e.evidence) ∧
  Ofuda.headers h.header files = true

def inspect (key file : Bytes) (files : List Bytes) : Option Ledger := do
  let h ← decode file
  guard (Index key files h)
  return h

theorem inspected {key : Bytes} {files : List Bytes} :
    inspect key file files = some h ↔ decode file = some h ∧ Index key files h := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Raw.Full.Static.guarded,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,read,_,pass,rfl⟩
    exact ⟨read,pass⟩
  · rintro ⟨read,pass⟩
    exact ⟨h,read,(),pass,rfl⟩

#print axioms fields
#print axioms unique
#print axioms inspected
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Files
