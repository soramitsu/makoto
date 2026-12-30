import HostMixedReceiptPublicBodies

/-! The observed Echo packet is complete before consulting the listener.
    The ordinary entries have their own proofs. All driver obligations
    reduce to safety of the parent at slot ten, including its workers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Listener
open NativeProof EvidenceReplay

/-- Reuse the result of the canonical reader for each item of the existing
    Echo release. The check still calls every program-dependent verifier. -/
def releaseOn (p : Schema.Program) :=
  EchoTyped.check p && PortRows.entries p && SendRows.acceptsLoop p 5 SendRows.echo &&
    EchoStats.verify p && (EchoProgram.shape p && EchoMainRows.check p && EchoServeRows.verify p) &&
    EchoDeclarations.verify p

def onProgram (p : Schema.Program) :=
  releaseOn p && HostReserve.VC.Package.Echo.ready p &&
    HostReserve.VC.Package.Echo.additional p && Transcript.entryShape p

def permits (d : Document) (p : Schema.Program) : Bool :=
  d.rules == 2 && HostReserve.VC.Package.Echo.Entrants.check p && onProgram p

def verify (bs observer : Bytes) (profile : String) (base : Bytes) (rows : List Bytes) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← Table.verify bs observer profile base rows
  guard (permits d p)
  return (d,p,t,ls)

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}

theorem releaseEq (read : Raw.decodeAll bs = some p) : releaseOn p = EchoProgram.release bs := by
  have window : WindowRows.decode bs = some p := by
    simpa only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  have model : EchoModel.decode bs = some p := by
    simpa only [EchoModel.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  simp only [releaseOn,EchoProgram.release,EchoProgram.functions,EchoProgram.verify,
    EchoTyped.verify,Subset.readExact,read,PortRows.entriesBytes,SendRows.loopBytes,
    EchoStats.verifyBytes,window,EchoDeclarations.verifyBytes,model,Option.any_some]

theorem exactEcho (read : Raw.decodeAll bs = some p) :
    onProgram p = true ↔ Transcript.echo bs = some p := by
  have model : EchoModel.decode bs = some p := by
    simpa only [EchoModel.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  simp only [onProgram,releaseEq read,Transcript.echo,HostReserve.VC.Package.Echo.inspect,
    HostReserve.VC.Package.Echo.verify,model,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Static.guarded,Bool.and_eq_true]
  simp [and_assoc]

theorem reused (seen : audit bs observer = some (d,p,t,ls)) :
    permits d p =
      (d.rules == 2 && HostReserve.VC.Package.Echo.Entrants.check p && (Transcript.echo bs).isSome) := by
  have read := (Table.readBack seen).1
  have same : onProgram p = (Transcript.echo bs).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [exactEcho read,Option.isSome_iff_exists]
    refine ⟨fun hit => ⟨_,hit⟩,?_⟩
    rintro ⟨q,hit⟩
    cases Option.some.inj ((Transcript.checked hit).1.symm.trans read)
    exact hit
  rw [permits,same]

theorem accepted : verify bs observer profile base rows = some (d,p,t,ls) ↔
    Table.verify bs observer profile base rows = some (d,p,t,ls) ∧ permits d p = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,_,_,_,seen,_,pass,rfl,rfl,rfl,rfl⟩
    exact ⟨seen,pass⟩
  exact fun ⟨seen,pass⟩ => ⟨_,_,_,_,seen,(),pass,rfl,rfl,rfl,rfl⟩

theorem full : verify bs observer profile base rows = some (d,p,t,ls) ↔
    Table.verify bs observer profile base rows = some (d,p,t,ls) ∧
      (d.rules == 2 && HostReserve.VC.Package.Echo.Entrants.check p &&
        (Transcript.echo bs).isSome) = true := by
  rw [accepted]
  apply and_congr_right
  intro seen
  rw [reused (Table.checked seen).audited]

variable (ok : verify bs observer profile base rows = some (d,p,t,ls))
include ok

theorem checked :
    Table.Checked bs observer profile base rows d p t ls ∧ version d = .two ∧
    Transcript.echo bs = some p ∧ HostReserve.VC.Package.Echo.Entrants.check p = true := by
  obtain ⟨seen,pass⟩ := full.mp ok
  have table := Table.checked seen
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists] at pass
  obtain ⟨⟨rules,entered⟩,q,read⟩ := pass
  cases Option.some.inj ((Transcript.checked read).1.symm.trans table.decoded)
  exact ⟨table,by simp [version,rules],read,entered⟩

theorem body {i : Nat} {f : Func} {code : Raw.Block} (slot : p.fns[i]? = some f)
    (codeAt : f.body = some code) : PublicBodies.Bound profile base rows d p t ls i f := by
  obtain ⟨table,two,_⟩ := checked ok
  exact PublicBodies.body table two slot codeAt

theorem pending (drivers : Drivers) (m : Meaning) :
    Transcript.Obligations p drivers ↔ @Transcript.Parent m p drivers := by
  obtain ⟨table,_,seen,_⟩ := checked ok
  constructor
  · exact (Transcript.pending seen).mp
  · intro safe
    have ready := (Transcript.pending seen).mpr safe
    exact ⟨table.model,fun model eqs => ⟨table.declared model eqs,(ready.2 model eqs).2⟩⟩

theorem certified {drivers : Drivers} {m : Meaning} (safe : @Transcript.Parent m p drivers) :
    Transcript.Certified bs p drivers :=
  Transcript.correct (checked ok).1.decoded ((pending ok drivers m).mpr safe)

end Receipts.Listener

#print axioms Receipts.Listener.releaseEq
#print axioms Receipts.Listener.exactEcho
#print axioms Receipts.Listener.reused
#print axioms Receipts.Listener.accepted
#print axioms Receipts.Listener.full
#print axioms Receipts.Listener.checked
#print axioms Receipts.Listener.body
#print axioms Receipts.Listener.pending
#print axioms Receipts.Listener.certified
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
