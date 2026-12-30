import ValidatorBridgeJoinNested
import HostFlowBytes
import DataGoalRule

/-! Use one join walk for ordinary calls, loans and host calls.
    Recheck the parameter mode restriction on each statement and
    delegate only non-control operations to the chosen static rules. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

namespace Interprocedural
open HostLive Static

inductive Route where
  | ordinary (rule : Calls.Rule)
  | host (allows : Nat → Bool)

def Route.action (p : Schema.Program) (f : Func) : Route → Action
  | .ordinary r => Calls.action r p f
  | .host allows => StaticFlow.action p f allows

def Route.block (p : Schema.Program) (f : Func) : Route → Check
  | .ordinary r => Calls.block r p f
  | .host allows => StaticFlow.block p f allows

def Route.arms (p : Schema.Program) (f : Func) : Route →
    List SwitchArm → Bool → Schema.Ty → St → Option (List Out)
  | .ordinary r => Calls.arms r p f
  | .host allows => StaticFlow.arms p f allows

def visit (p : Schema.Program) (f : Func) (route : Route) (check : Check) : Action :=
  fun k s => do
    guard (Calls.gentle f k)
    inspectWith p f (route.action p f) check k s

abbrev walk (p : Schema.Program) (f : Func) (route : Route) :=
  scanWith (visit p f route)

abbrev Matches (p : Schema.Program) (f : Func) (route : Route) (check : Check) :=
  ∀ code, Refines (check code) (route.block p f code)

variable {p : Schema.Program} {f : Func} {check : Check} {route : Route}

theorem armsOf (same : Matches p f route check) (as : List SwitchArm) (moved : Bool) (t : Schema.Ty) :
    Refines (checkArms p f check as moved t) (route.arms p f as moved t) := by
  induction as with
  | nil => intro _ _ ok; cases route <;> exact ok
  | cons arm rest ih =>
    obtain ⟨pat,code⟩ := arm
    intro st result ok
    simp only [checkArms,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,⟨u,found,test⟩,xs,tail,done⟩ := ok
    cases route
    · simp only [Route.arms,Calls.arms,Calls.arm,Option.bind_eq_bind,Option.bind_eq_some_iff]
      exact ⟨x,⟨u,found,same code test⟩,xs,ih tail,done⟩
    simp only [Route.arms,StaticFlow.arms,StaticFlow.arm,Option.bind_eq_bind,Option.bind_eq_some_iff]
    exact ⟨x,⟨u,found,same code test⟩,xs,ih tail,done⟩

theorem inspected (same : Matches p f route check) (k : StmtKind) :
    Refines (inspectWith p f (route.action p f) check k) (route.action p f k) := by
  intro st result ok
  cases k <;> try exact ok
  all_goals
    simp only [inspectWith,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
      Option.pure_def,Option.some.injEq,Prod.exists] at ok
    cases route
    case' ordinary =>
      simp only [Route.action,Calls.action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
        Option.pure_def,Option.some.injEq,Prod.exists]
    case' host =>
      simp only [Route.action,StaticFlow.action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
        Option.pure_def,Option.some.injEq,Prod.exists]
  all_goals
    first
    | obtain ⟨t,u,get,v,ty,a,one,b,two,found,joined,rfl⟩ := ok
      exact ⟨t,u,get,v,ty,a,same _ one,b,same _ two,by rw [gathered joined]⟩
    | obtain ⟨t,u,get,v,ty,outs,run,found,joined,rfl⟩ := ok
      exact ⟨t,u,get,v,ty,outs,armsOf same _ _ t run,by rw [gathered joined]⟩
    | obtain ⟨r,loop,found,joined,rfl⟩ := ok
      exact ⟨r,iterated (roundOf (same _) (same _)) loop,by rw [gathered joined]⟩

theorem scanned {n : Nat} : Matches p f route (walk p f route n) := by
  induction n with
  | zero => intro _ _ _ ok; cases ok
  | succ n ih =>
    intro code st result ok
    cases code with
    | nil => cases route <;> exact ok
    | cons x xs =>
      obtain ⟨k,site,span⟩ := x
      simp only [walk,visit,scanWith,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨a,⟨x,guardedAt,first⟩,tail⟩ := ok
      cases route
      case' ordinary =>
        simp only [Route.block,Calls.block,Calls.stmt,Option.bind_eq_bind,Option.bind_eq_some_iff]
      case' host =>
        simp only [Route.block,StaticFlow.block,StaticFlow.stmt,Option.bind_eq_bind,Option.bind_eq_some_iff]
      all_goals
        refine ⟨a,⟨x,guardedAt,inspected ih k first⟩,?_⟩
        cases h : a.next with
        | none => simpa only [h] using tail
        | some u =>
          simp only [h,Option.bind_eq_some_iff] at tail
          obtain ⟨b,rest,endAt⟩ := tail
          simp only [Option.bind_eq_some_iff]
          exact ⟨b,ih xs rest,endAt⟩

#print axioms armsOf
#print axioms inspected
#print axioms scanned
end Interprocedural
end Makoto.S1.ValidatorBridge.Flow.Joins
