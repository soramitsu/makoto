import HostFlowDynamicAutomaticReplay
import HostMixedPrintedObserver

/-! Select the Windows Ofuda projection from its bytes. Match the two
    known vocabulary families explicitly. Digest fields are data here.
    File identity, digest computation, signing and the native rebuild
    are checked independently by the release process. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Generated.Ofuda
open NativeProof EvidenceReplay CoreJson

structure Entry where
  id : String
  cls : String
  goal : Bytes
  evidence : Bytes
  span : String

structure Header where
  family : Binding.Profile
  package : String
  target : String
  base : Bytes
  entries : List Entry

def Header.profile (h : Header) : String :=
  match h.family with
  | .one => "makoto-linear/3"
  | .two => "makoto-linear/4"

def Header.ask (h : Header) (r : Entry) : Expected :=
  ⟨h.profile,h.base,r.id,r.goal⟩

def family (tools : J) : Option Binding.Profile := do
  let kernel ← field tools "kernel"
  let .str "makoto-linear" ← field kernel "name" | none
  match ← field tools "ukehi_rules", ← field tools "saniwa_profile",
      ← field tools "makoto", ← field kernel "version", ← field tools "portfolio" with
  | .nat 1,.str "makoto-linear/3",.str "0.1.0",.str "3",.str "linear-elimination/3" => return .one
  | .nat 2,.str "makoto-linear/4",.str "0.2.0",.str "4",.str "linear-elimination/4" => return .two
  | _,_,_,_,_ => none

def entry : J → Option Entry
  | .obj [("axioms",.arr []),("class",.str cls),("depends_on",.arr []),
          ("evidence",.str ev),("goal",.str goal),("id",.str id),("span",.str span),
          ("status",.str "proved")] => do
      let digest ← EvidenceRead.digest (.str goal)
      let evidence ← EvidenceRead.digest (.str ev)
      return ⟨id,cls,digest,evidence,span⟩
  | _ => none

def summary (n : Nat) : J → Bool
  | .obj [("assumed",.nat 0),("open",.nat 0),("proved",.nat proved),("total",.nat total)] =>
      proved == n && total == n
  | _ => false

def contents (j : J) : Option (List J) := do
  let .arr [] ← field j "assumptions" | none
  let .arr rows ← field j "obligations" | none
  guard (summary rows.length (← field j "summary"))
  return rows

def project (j : J) : Option Header := do
  let .nat 1 ← field j "ofuda" | none
  let .str "2027" ← field j "edition" | none
  let .str "S0" ← field j "stage" | none
  let pkg ← field j "package"
  let .str "bin" ← field pkg "kind" | none
  let .str name ← field pkg "name" | none
  let .str target ← field (← field j "codegen") "target" | none
  guard (target == "aarch64-pc-windows-msvc" || target == "x86_64-pc-windows-msvc")
  let rules ← family (← field j "toolchain")
  let .str base ← field j "base" | none
  let bytes ← EvidenceRead.digest (.str base)
  let entries ← (← contents j).mapM entry
  return ⟨rules,name,target,bytes,entries⟩

def decode (bytes : Bytes) : Option Header := do
  let tree ← Raw.jsonAt (bytes.length+1) bytes
  guard (Windows.CoreBytes.encode (bytes.length+1) tree = some (packed 24 bytes))
  project tree

abbrev Represents (bytes : Bytes) := Windows.CoreBytes.Projected (Raw.pack bytes) project

theorem unique {bytes : Bytes} {h : Header} (ok : decode bytes = some h) :
    ∀ other, Represents bytes other ↔ other = h := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    packedEq] at ok
  obtain ⟨tree,_,_,same,read⟩ := ok
  have yes : Represents bytes h := ⟨bytes.length+1,tree,same,read⟩
  exact fun _ => ⟨fun other => other.unique yes,fun e => e.symm ▸ yes⟩

#print axioms unique
end Generated.Ofuda
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
