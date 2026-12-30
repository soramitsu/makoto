import HostFlowDynamicReduced
import HostFixedFollows
import HostLoopContracts

/-! Recover a host execution row from the published questions of a
    checked body with local control flow, host calls and bounded loops.
    For each observation, interpret the private host symbols anew.
    The original contract must be independent of those symbols. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Loops
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def inspect (p : Schema.Program) (i : Nat) : Option (Block × List Obligation) := do
  let f ← p.fns[i]?
  guard (EchoReserve.contracts f && HostQuestions.Fixed.modeled p id)
  Repeat.questions p i

variable {p : Schema.Program} {i : Nat} {t : Packet} {bs : List UInt8}
    {code : Block} {gs : List Obligation} {f : Func} {args : List Full.Value}

/-- The loop rule checks its own walk, so recover the priority decision
    and the actual ordered rows before applying its execution theorem. -/
theorem original [Meaning] (ordered : Ordered p t)
    (ok : Repeat.questions p i = some (code,gs)) :
    (i,gs) ∈ t.functions ∧ Wrapper.AllGoals p gs := by
  simp only [Repeat.questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,f,idx,_,body,_,_,_,_,_,_,_,refused,terms,gen,rfl,rfl⟩ := ok
  obtain ⟨_,inside,picked,yes⟩ := ordered.atBody idx (by simp [body])
  simp only [EchoProgram.picked,HostQuestions.goals,refused,gen] at picked
  cases picked
  exact ⟨inside,yes⟩

/-- Interpret the published rows in a model agreeing with the actual
    observation, then transfer the precondition and promises back. -/
theorem run [Meaning] (read : decodeAll bs = some p)
    (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (ok : inspect p i = some (code,gs)) (idx : p.fns[i]? = some f)
    (typed : Static.Admissible p f args) (req : Requires p f args)
    (input : Calls.Oracle) (obs : Machine.Obs) (w : Effects.World)
    (b : Raw.Budget) (depth : 0 < b.depth) (limit : Bool) (fuel : Nat)
    (time : limit = false → Repeat.duration code + 1 ≤ b.steps ∧
      10 * (Repeat.duration code + 1) + 4 ≤ fuel) :
    Machine.VC.satisfies p i args input obs w b fuel limit (promises args) := by
  simp only [inspect,idx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,⟨independent,compatible⟩,test⟩ := ok
  obtain ⟨m,eqs,agreement⟩ := HostQuestions.Fixed.jointModel obs compatible
  have published := @original p i t code gs m (ordered m eqs) test
  have proof := (@Repeat.allGoalsCorrect p i code gs obs m bs read test agreement published.2).2.2
  have result := proof f idx args typed (EchoReserve.pre independent req)
    input w b depth limit fuel time
  exact Wrapper.consequence idx result (fun _ _ _ _ h => EchoReserve.post independent h)

/-- The bound depends on the body alone and is uniform across worlds,
    observations and all later replies. -/
theorem execution [Meaning] (read : decodeAll bs = some p)
    (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (ok : inspect p i = some (code,gs)) : Execution [i] p := by
  intro j inside f body idx present args typed req input
  cases List.mem_singleton.mp inside
  refine ⟨fun obs w b depth n => run read ordered ok idx typed req input obs w b depth
    true n (by simp),fun _ => ⟨10 * (Repeat.duration code + 1) + 4,?_⟩⟩
  intro b depth steps obs w n fuel
  exact run read ordered ok idx typed req input obs w b (by omega) false n (by omega)

theorem allocation [Meaning] (read : decodeAll bs = some p)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t)
    (ok : inspect p i = some (code,gs)) (cursor : Nat) :
    HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p cursor i :=
  liftRow decl (execution read ordered ok) cursor

#print axioms original
#print axioms run
#print axioms execution
#print axioms allocation
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Loops
