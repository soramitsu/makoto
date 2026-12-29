import HostMixedEcho
import HostEchoEntrants

/-! Combine the fourteen ordinary contract derivations with Echo's
    declaration and body checks. The resulting package theorem takes
    exactly one remaining entry check for Echo. This check includes
    the continuations of any scheduled workers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {drivers : Drivers} {M : Meaning}

inductive Route where
  | ordinary (r : WindowsContracts.Route)
  | parent

def release (bs : List UInt8) : Route → Option Schema.Program
  | .ordinary r => Coverage.release bs r
  | .parent => echo bs

def Remaining [Meaning] (p : Schema.Program) (drivers : Drivers) : Route → Prop
  | .ordinary _ => True
  | .parent => Parent p drivers

theorem notScalar (ok : echo bs = some p) : ¬Coverage.Certified bs p drivers := by
  intro old
  obtain ⟨m,eqs⟩ := old.2.1
  have decl := (old.2.2 m eqs).1
  have questions := (Package.Echo.inspected (checked ok).2.1).2.1
  exact @Package.Echo.notScalar p m questions.declarations decl.2.2

theorem pending (ok : echo bs = some p) :
    Obligations p drivers ↔ @Parent M p drivers := by
  obtain ⟨_,seen,shape⟩ := checked ok
  obtain ⟨_,_,_,model,results⟩ := Package.Echo.inspected seen
  constructor
  · intro verified
    obtain ⟨m,eqs⟩ := model
    have main : @Parent m p drivers :=
      (parent shape).mp (fun n => (rows.mp ((verified.2 m eqs).2 n)) 10)
    exact retain shape main
  · intro safety
    refine ⟨model,?_⟩
    intro m eqs
    obtain ⟨decl,boundary⟩ := results m eqs
    exact ⟨decl,fun n => (reduce boundary).mpr
      ((parent shape).mpr (retain shape safety) n)⟩

variable {r : Route}

theorem inspect (ok : release bs r = some p) :
    Raw.decodeAll bs = some p ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
    (∀ m, Raw.Full.Goal.Follows p m → @Package.TranscriptDeclarations m p) ∧
      ∀ drivers m, Obligations p drivers ↔ @Remaining m p drivers r := by
  cases r with
  | ordinary chosen =>
    have passed := (Coverage.accepted (r := chosen) ok).1
    obtain ⟨read,_,_⟩ := WindowsContracts.decoded passed
    refine ⟨read,WindowsContracts.modeled passed,?_,?_⟩
    · intro m eqs
      exact @Package.Declarations.transcript m p
        (@Coverage.completeDeclarations _ _ _ m eqs ok)
    · intro choices m
      exact ⟨fun _ => True.intro,fun _ => (windows ok choices).1⟩
  | parent =>
    obtain ⟨read,seen,_⟩ := checked ok
    obtain ⟨_,_,_,model,results⟩ := Package.Echo.inspected seen
    exact ⟨read,model,fun m eqs => (results m eqs).1,fun _ _ => pending ok⟩

theorem obtainResult (ok : release bs r = some p) (needed : @Remaining M p drivers r) :
    Certified bs p drivers := by
  obtain ⟨read,_,_,iff⟩ := inspect ok
  exact correct read ((iff drivers M).mpr needed)

theorem observed (ok : release bs .parent = some p)
    (ready : Package.Echo.Entrants.check p = true)
    (eqs : Raw.Full.Goal.Follows p M) (drivers : Drivers) :
    @EchoProgram.AllQuestions p M ∧
      (∀ i, i ∈ Package.Echo.ordinary →
        ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
          Static.Admissible p f (Package.Echo.Entrants.args i) ∧
          @Requires M p f (Package.Echo.Entrants.args i) ∧ ∀ next, @Row M p next drivers i) ∧
      Package.Echo.NoEntry p 7 ∧ Package.Echo.NoEntry p 14 := by
  obtain ⟨_,release,_,_,all⟩ := Package.Echo.inspected (checked ok).2.1
  have boundary := (all M eqs).2
  refine ⟨release.all eqs,?_,boundary.worker,boundary.closure⟩
  intro i inside
  obtain ⟨f,code,atFn,body,good,pre,passed⟩ :=
    Package.Echo.Entrants.concrete boundary ready inside
  exact ⟨f,code,atFn,body,good,pre,fun next => ordinary (passed next).2⟩

#print axioms observed
#print axioms notScalar
#print axioms pending
#print axioms inspect
#print axioms obtainResult
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
