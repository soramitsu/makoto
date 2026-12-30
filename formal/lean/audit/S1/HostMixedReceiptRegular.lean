import HostMixedReceiptTable

/-! Require the regular generator on every executable body, the
    ordinary call and declaration checks, and example plans. These
    hypotheses are independent of receipt acceptance and establish
    the package implication directly from the public goals. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Regular
open NativeProof EvidenceReplay

def permits (p : Schema.Program) : Bool :=
  Calls.accepts handed p && layered p && Machine.VC.NoHostBodies p &&
  p.fns.all (fun f => !f.body.isSome || (Raw.Full.Goal.goals p f).isSome) &&
  HostReserve.Bridge.declarations p &&
  p.examples.all (fun e => (ExampleGoals.plan p e).isSome)

def verify (bs observer : Bytes) (profile : String) (base : Bytes) (rows : List Bytes) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← Table.verify bs observer profile base rows
  guard (permits p)
  return (d,p,t,ls)

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}

theorem ready (pass : permits p = true) :
    Ready p ∧ HostReserve.Bridge.declarations p = true ∧ Plans p := by
  simp only [permits,Bool.and_eq_true,List.all_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨calls,levels⟩,noHost⟩,generated⟩,decl⟩,plans⟩ := pass
  refine ⟨⟨⟨calls,levels,noHost⟩,?_⟩,decl,fun e mem => Option.isSome_iff_exists.mp (plans e mem)⟩
  intro i f hit body
  simpa only [body,Bool.not_true,Bool.false_or] using
    generated f (List.mem_iff_getElem?.mpr ⟨i,hit⟩)

theorem ofGoals [m : Meaning] (pass : permits p = true) (gen : generate p = some t)
    (checks : Table.localChecks p t = true) (eqs : Raw.Full.Goal.Follows p m)
    (publicOK : ∀ g ∈ published t, g.valid p) :
    Raw.Full.Goal.Package.Correct p ∧ HostReserve.VC.Package.Declarations p ∧
    ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next := by
  obtain ⟨static,decl,plans⟩ := ready pass
  have laws := (Bool.and_eq_true ..).mp checks |>.2
  have table := Discharged.restore gen publicOK fun g mem =>
    Laws.valid eqs (List.all_eq_true.mp laws g mem)
  refine ⟨rawCorrect static table,declarations plans table,?_⟩
  intro next
  have all := reserve static decl table next
  exact ⟨all,HostReserve.VC.Package.equivalent.mp all⟩

theorem accepted : verify bs observer profile base rows = some (d,p,t,ls) ↔
    Table.verify bs observer profile base rows = some (d,p,t,ls) ∧ permits p = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,_,_,_,seen,_,pass,rfl,rfl,rfl,rfl⟩
    exact ⟨seen,pass⟩
  exact fun ⟨seen,pass⟩ => ⟨_,_,_,_,seen,(),pass,rfl,rfl,rfl,rfl⟩

variable (ok : verify bs observer profile base rows = some (d,p,t,ls))
include ok

theorem checked :
    Table.Checked bs observer profile base rows d p t ls ∧ Ready p ∧ Basis p := by
  obtain ⟨hit,pass⟩ := accepted.mp ok
  have tab := Table.checked hit
  obtain ⟨static,decl,plans⟩ := ready pass
  exact ⟨tab,static,tab.model,plans,decl,Or.inl static⟩

theorem certified :
    Binding.Result bs (version d) p t d.inventory ls ∧
    HostReserve.VC.Package.Certified bs p ∧
    (∀ m, Raw.Full.Goal.Follows p m → @Raw.Full.Goal.Package.Correct m p) ∧
    ∀ drivers, Coverage.Obligations p drivers ∧ Coverage.Certified bs p drivers ∧
      Transcript.Obligations p drivers ∧ Transcript.Certified bs p drivers := by
  obtain ⟨tab,static,basis⟩ := checked ok
  exact ⟨Binding.interpreted tab.decoded tab.printed.bound basis tab.valid,
    Discharged.certified tab.decoded basis tab.valid,
    fun m eqs => rawCorrect static (tab.valid m eqs),
    Discharged.complete tab.decoded basis tab.valid⟩

end Receipts.Regular

#print axioms Receipts.Regular.ready
#print axioms Receipts.Regular.ofGoals
#print axioms Receipts.Regular.accepted
#print axioms Receipts.Regular.checked
#print axioms Receipts.Regular.certified
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
