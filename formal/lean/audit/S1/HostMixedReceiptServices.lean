import HostMixedReceiptPublicBodies

/-! The four ordinary service routes also need the checked host interpretation
    of their bodies. Receipts supply ordered question and declaration validity.
    The release's service-specific verifier supplies execution for every budget,
    host and allocator. Neither check replaces the other. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Services
open NativeProof EvidenceReplay

def supported : WindowsContracts.Route → Bool
  | .gate | .files | .crypto | .tls => true
  | _ => false

/-- Reuse the program parsed by Table.verify. Each service branch is exactly
    WindowsContracts.passes with its byte read supplied by the same table. -/
def passesOn (p : Schema.Program) : WindowsContracts.Route → Bool
  | .gate =>
    (GateRaw.Release.shapeOK p && GateRaw.Entry.checkMain p) &&
    (GateCover.verify p && GateRows.verify p && GateExamples.verify p &&
      GateHelpers.verify p && GateRun.schedule p)
  | .files => FilesExamples.verify p && FilesMainRows.schedule p && FilesCover.verify p
  | .crypto => CryptoRun.verify p
  | .tls => TlsCalls.release p && TlsWhole.schedule p
  | _ => false

def inspect (r : WindowsContracts.Route) (p : Schema.Program) :=
  passesOn p r && HostReserve.Bridge.declarations p && GateRaw.Drive.bodyless p && Laws.modeled p id

def permits (r : WindowsContracts.Route) (d : Document) (p : Schema.Program) : Bool :=
  supported r && d.rules == 2 &&
  p.examples.all (fun e => (ExampleGoals.plan p e).isSome) &&
  p.fns.all (fun f => !f.body.isSome || (HostQuestions.goals p f).isSome) &&
  inspect r p

def verify (bs observer : Bytes) (profile : String) (base : Bytes) (rows : List Bytes)
    (r : WindowsContracts.Route) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← Table.verify bs observer profile base rows
  guard (permits r d p)
  return (d,p,t,ls)

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}
    {r : WindowsContracts.Route} {i : Nat} {f : Func} {code : Raw.Block}

theorem reused (read : Raw.decodeAll bs = some p) (kind : supported r = true) :
    passesOn p r = WindowsContracts.passes bs r := by
  have window : WindowRows.decode bs = some p := by
    simpa only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  have gate : GateRaw.Release.decode bs = some p := by
    simpa only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  cases r with
  | gate => simp only [passesOn,WindowsContracts.passes,GateRun.verify,GateRaw.Entry.verify,
      gate,window,Option.any_some]
  | tls => simp only [passesOn,WindowsContracts.passes,TlsWhole.verify,window,Option.any_some]
  | files => simp only [passesOn,WindowsContracts.passes,FilesRelease.verify,window,Option.any_some]
  | crypto => simp only [passesOn,WindowsContracts.passes,CryptoRun.verifyBytes,window,Option.any_some]
  | _ => contradiction

theorem exactHost (read : Raw.decodeAll bs = some p) (kind : supported r = true) :
    inspect r p = true ↔ WindowsContracts.verify bs r = some p := by
  have window : WindowRows.decode bs = some p := by
    simpa only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using read
  simp only [inspect,reused read kind,WindowsContracts.verify,window,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Static.guarded,Bool.and_eq_true]
  simp [and_assoc]

structure Ready (bs : Bytes) (r : WindowsContracts.Route) (d : Document) (p : Schema.Program) : Prop where
  service : supported r = true
  rules : version d = .two
  plans : Plans p
  generated : ∀ (i : Nat) f, p.fns[i]? = some f → f.body.isSome = true →
      (HostQuestions.goals p f).isSome = true
  host : WindowsContracts.verify bs r = some p

theorem ready (read : Raw.decodeAll bs = some p)
    (pass : permits r d p = true) : Ready bs r d p := by
  simp only [permits,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨kind,rules⟩,plans⟩,generated⟩,host⟩ := pass
  have ok := (exactHost read kind).mp host
  refine ⟨kind,by simp [version,rules],fun e mem => Option.isSome_iff_exists.mp (plans e mem),?_,ok⟩
  intro i g hit body
  simpa only [body,Bool.not_true,Bool.false_or] using
    generated g (List.mem_iff_getElem?.mpr ⟨i,hit⟩)

theorem accepted : verify bs observer profile base rows r = some (d,p,t,ls) ↔
    Table.verify bs observer profile base rows = some (d,p,t,ls) ∧ permits r d p = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,_,_,_,seen,_,pass,rfl,rfl,rfl,rfl⟩
    exact ⟨seen,pass⟩
  exact fun ⟨seen,pass⟩ => ⟨_,_,_,_,seen,(),pass,rfl,rfl,rfl,rfl⟩

variable (ok : verify bs observer profile base rows r = some (d,p,t,ls))
include ok

theorem checked :
    Table.Checked bs observer profile base rows d p t ls ∧ Ready bs r d p ∧ Basis p := by
  obtain ⟨hit,pass⟩ := accepted.mp ok
  have tab := Table.checked hit
  have host := ready tab.decoded pass
  refine ⟨tab,host,tab.model,host.plans,(WindowsContracts.decoded host.host).2.2.1,Or.inr ?_⟩
  intro m eqs
  exact @WindowsContracts.goals m bs r p eqs host.host

theorem certified :
    Binding.Result bs .two p t d.inventory ls ∧
    HostReserve.VC.Package.Certified bs p ∧
    ∀ drivers, Coverage.Obligations p drivers ∧ Coverage.Certified bs p drivers ∧
      Transcript.Obligations p drivers ∧ Transcript.Certified bs p drivers := by
  obtain ⟨tab,host,basis⟩ := checked ok
  have bound := tab.printed.bound
  rw [host.rules] at bound
  exact ⟨Binding.interpreted tab.decoded bound basis tab.valid,
    Discharged.certified tab.decoded basis tab.valid,Discharged.complete tab.decoded basis tab.valid⟩

theorem body (slot : p.fns[i]? = some f) (codeAt : f.body = some code) :
    PublicBodies.Bound profile base rows d p t ls i f ∧
    ∃ gs, HostQuestions.goals p f = some gs ∧ (i,gs) ∈ t.functions ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Wrapper.AllGoals m p gs ∧
        ∀ next drivers, @Transcript.Row m p next drivers i := by
  obtain ⟨tab,host,_⟩ := checked ok
  have present : f.body.isSome = true := by simp [codeAt]
  obtain ⟨gs,generated⟩ := Option.isSome_iff_exists.mp (host.generated i f slot present)
  obtain ⟨model,eqs⟩ := tab.model
  obtain ⟨_,mem,chosen,_⟩ := (tab.valid model eqs).atBody slot present
  simp only [EchoProgram.picked,generated,Option.some.injEq] at chosen
  cases chosen
  refine ⟨PublicBodies.body tab host.rules slot codeAt,_,generated,mem,?_⟩
  intro m follows
  letI : Meaning := m
  refine ⟨(tab.valid m follows).body.valid _ mem,?_⟩
  intro next drivers
  exact Transcript.rows.mp (Coverage.liftTable (WindowsContracts.goals follows host.host next)) i

end Receipts.Services

#print axioms Receipts.Services.reused
#print axioms Receipts.Services.exactHost
#print axioms Receipts.Services.ready
#print axioms Receipts.Services.accepted
#print axioms Receipts.Services.checked
#print axioms Receipts.Services.certified
#print axioms Receipts.Services.body
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
