import HostCellJoinedMain
import HostEchoEntrants

/-! Use the same decoded program for the ordinary postconditions,
    the complete declaration transcript, and the scheduled parent.
    The budgeted scheduler theorem does not imply the ordinary
    engine's package predicate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.Minimum
open HostReserve.VC.Package.Echo
open Worker.Joint.Single (cells)

def verify (bs : List UInt8) : Option (Schema.Program × Chain) := do
  let (p,s) ← Decision.inspect bs
  guard (mainSlot p && Prefix.verified p && Entrants.check p)
  let _ ← HostReserve.VC.Package.Echo.inspect bs
  return (p,s)

structure Ordinary [Meaning] (p : Schema.Program) : Prop where
  declarations : HostReserve.VC.Package.TranscriptDeclarations p
  table : ∀ i, (∃ f code, p.fns[i]? = some f ∧ f.body = some code) ↔
    i ∈ HostReserve.VC.Package.Echo.ordinary ∨ i = 7 ∨ i = 10 ∨ i = 14
  inhabit : ∀ i ∈ HostReserve.VC.Package.Echo.ordinary, ∃ f code,
    p.fns[i]? = some f ∧ f.body = some code ∧
    Static.Admissible p f (Entrants.args i) ∧ Requires p f (Entrants.args i) ∧
    ∀ next, HostReserve.VC.Package.slot HostReserve.VC.Package.goals p next i ∧
      HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p next i
  ordinaryFailure : ¬HostReserve.VC.Package.Correct p 0

def Launch (p : Schema.Program) (s : Chain) :=
  ∀ tape, ∃ r z child w f b sp,
    Tasks.Reachable (Race.system p tape grant) (.running s.firstPool) (.running r) ∧
    r.tasks.read 2 = some (.live 14 w) ∧ EchoStart.Worker p f b sp ∧
    Child.Dispatch p f b (Positive.withTape z tape) root.budget cells 1 0
      (Positive.withTape child tape) (Positive.withTape w tape)

variable {p : Schema.Program} {bs : List UInt8} {s : Chain}

theorem extract (ok : verify bs = some (p,s)) :
    Decision.inspect bs = some (p,s) ∧ mainSlot p = true ∧ Prefix.verified p = true ∧
    Entrants.check p = true ∧ HostReserve.VC.Package.Echo.inspect bs = some p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,dec,_,⟨⟨sig,prefixOk⟩,entryOk⟩,q,seen,rfl,rfl⟩ := ok
  have same := (Decision.inspectSound dec).1
  cases (same q).mp (((inspected seen).1 q).mpr rfl)
  exact ⟨dec,sig,prefixOk,entryOk,seen⟩

theorem launch (dec : Decision.inspect bs = some (p,s)) : Launch p s := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,_,z,child,_,_,_,checked,_⟩ := Decision.inspectSound dec
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  intro tape
  obtain ⟨before,_,_,_,w,worker,d,rows⟩ :=
    Choices.exhaustive (o := grant) input fn rfl rfl refused granted (Race.service p (Prefix.action p) tape)
  have append {m : Mutex.Machine} {r u v : State}
      (first : Tasks.Reachable m r u) (later : Tasks.Reachable m u v) :
      Tasks.Reachable m r v := by
    induction later with
    | refl => exact first
    | step _ go prev => exact .step prev go
  exact ⟨_,z,child,w,_,_,_,append before (Choices.reachable rows .childFirst).1,rfl,worker,
    Positive.replay d tape⟩

#print axioms launch

theorem release (ok : verify bs = some (p,s)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧
    Launch p s ∧ (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Ordinary model p ∧ ∃ f c t, @Main model p f c t := by
  obtain ⟨dec,sig,ready,enters,seen⟩ := extract ok
  obtain ⟨same,questions,_,model,all⟩ := inspected seen
  refine ⟨same,questions,launch dec,model,?_⟩
  intro m law
  obtain ⟨decl,boundary⟩ := all m law
  exact ⟨⟨decl,fun _ => HostReserve.VC.Package.Echo.partition boundary.table,fun _ => Entrants.concrete boundary enters,
    boundary.incorrect⟩,@checked m p bs s dec ready sig⟩

#print axioms release

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
