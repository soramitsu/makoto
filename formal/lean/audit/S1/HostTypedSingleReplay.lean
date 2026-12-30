import HostTypedReadProgram

/-! Read one Windows archive against the same checked source. The
    target is an input. No file, certificate or header from the
    other architecture is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}

namespace Single
open CoreVC.Native
variable {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}

inductive Target where
  | x64
  | arm64

def triple : Target → String
  | .x64 => "x86_64-pc-windows-msvc"
  | .arm64 => "aarch64-pc-windows-msvc"

def stamps (p : Schema.Program) (prelude : Bytes) (h : Ofuda.Files.Ledger) : Bool :=
  match Ofuda.Definitions.render p with
  | none => false
  | some data => decide (SHA256.tagged "prelude" prelude = some h.prelude ∧
      SHA256.tagged "definitions" data = some h.definitions)

def Printed (p : Schema.Program) (prelude : Bytes) (h : Ofuda.Files.Ledger) :=
  SHA256.tagged "prelude" prelude = some h.prelude ∧
  ∃ data, Ofuda.Definitions.render p = some data ∧ Ofuda.Definitions.Complete p data ∧
    SHA256.tagged "definitions" data = some h.definitions

theorem printed : stamps p prelude h = true ↔ Printed p prelude h := by
  constructor
  · intro ok
    unfold stamps at ok
    split at ok
    · contradiction
    rename_i data gen
    obtain ⟨a,b⟩ := of_decide_eq_true ok
    exact ⟨a,data,gen,Ofuda.Definitions.complete gen,b⟩
  rintro ⟨a,data,gen,_,b⟩
  simp [stamps,gen,a,b]

variable {target : Target}

def replay (target : Target) (bs prelude file : Bytes) (rows : List Bytes)
    (p : Schema.Program) (t : Packet) : Option Ofuda.Files.Ledger := do
  let key ← SHA256.tagged "core" bs
  let h ← Ofuda.Files.inspect key file rows
  guard (h.header.target == triple target)
  guard (stamps p prelude h && Ofuda.Files.goals p t h)
  let _ ← Ofuda.labels p t h.header
  guard (rowsPass p h.header.profile h.header.base rows (Discharged.published t))
  return h

theorem replayIff (read : program bs depth budget n = some (p,t,ids,fid,r)) :
    replay target bs prelude file rows p t = some h ↔
    Ofuda.Files.Bound bs file rows h ∧ h.header.target = triple target ∧
    Printed p prelude h ∧ Ofuda.Files.goals p t h = true ∧
    ∃ ls, Ofuda.verify bs file rows depth budget = some (p,t,ids,h.header,ls) := by
  have exec := (framedIff.mp (programIff.mp read).1).1
  have checked := (WindowsPair.inspected.mp (executableIff.mp exec).1).1
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,tag,_,use,_,arch,_,⟨docs,goals⟩,ls,labels,_,claims,rfl⟩
    have bound := Ofuda.Files.bound tag use
    exact ⟨bound,arch,printed.mp docs,goals,ls,Ofuda.verified.mpr
      ⟨bound.original,bound.certs,labels,Automatic.rechecked.mpr ⟨checked,claims⟩⟩⟩
  rintro ⟨bound,arch,docs,goals,ls,run⟩
  obtain ⟨_,_,labels,proof⟩ := Ofuda.verified.mp run
  have use : Ofuda.Files.inspect h.core file rows = some h := Ofuda.Files.inspected.mpr
    ⟨bound.decode,rfl,bound.base,bound.present,bound.ids,bound.addresses,bound.evidence,bound.certs⟩
  exact ⟨_,bound.core,h,use,(),arch,(),⟨printed.mpr docs,goals⟩,ls,labels,(),
    (Automatic.rechecked.mp proof).2,rfl⟩

#print axioms printed
#print axioms replayIff
end Single
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
