import ValidatorBridgeJoinLog

/-! Erasing the observations of any arm, loop or block gives
    the same result and failure behavior as the unlogged walk. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Nested
open Schema Raw Raw.Full Static
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable (p : Schema.Program) (f : Func)

def branches (check : Trace) (moved : Bool) (t : Schema.Ty) (s : St) : List SwitchArm → Log (List Out)
  | [] => return []
  | arm::rest => do
    let u ← lift (Static.arrive p f moved t s arm.pattern)
    let x ← check arm.body u
    let tail ← branches check moved t s rest
    return x::tail

def project (c : Trace) : Check := fun b s => erase (c b s)

theorem branched (check : Trace) (moved : Bool) (t : Schema.Ty) (s : St) (arms : List SwitchArm) :
    erase (branches p f check moved t s arms) = checkArms p f (project check) arms moved t s := by
  induction arms with
  | nil => rfl
  | cons a xs ih =>
    simp only [branches,sequenced,lifted,ready,ih,checkArms,List.mapM_cons,project,
      Option.bind_eq_bind,Option.pure_def]
    cases Static.arrive p f moved t s a.pattern <;> rfl

def inspect (fallback : Action) (check : Trace) : StmtKind → St → Log Out
  | .If c yes no,st => do
    let (t,u) ← lift (Static.operand p f st c)
    lift (guard (t = .Bool))
    let a ← check yes u
    let b ← check no u
    let found ← lift (gather (a.next.toList ++ b.next.toList))
    return ⟨found,a.exits ++ b.exits⟩
  | .Switch o arms,st => do
    let (t,u) ← lift (Static.operand p f st o)
    lift (guard (Static.exhaustive p t (arms.map (·.pattern))))
    let moved := match o with | .Move _ => true | _ => false
    let all ← branches p f check moved t u arms
    let found ← lift (gather (all.filterMap (·.next)))
    return ⟨found,all.flatMap (·.exits)⟩
  | .While head cond _ _ body _,st => do
    let r ← rounds (pass p f (check head) cond (check body)) (patience f) st
    let found ← lift (gather r.leave)
    return ⟨found,r.outs⟩
  | k,st => lift (fallback k st)

theorem inspected (a : Action) (check : Trace) (k : StmtKind) (s : St) :
    erase (inspect p f a check k s) = inspectWith p f a (project check) k s := by
  cases k <;> first | exact lifted _ | skip
  all_goals simp only [inspect,inspectWith,sequenced,lifted,ready,branched,fixed,passed,project,Option.pure_def] <;> rfl

def route (a : Action) (check : Check) : Action := fun k s => do
  guard (Calls.gentle f k)
  inspectWith p f a check k s

def trace (a : Action) : Nat → Nat → Trace
  | 0,_,_,_ => lift none
  | _+1,_,[],s => pure ⟨some s,[]⟩
  | n+1,d,⟨k,site,_⟩::xs,s => do
    lift (guard (Calls.gentle f k))
    let v ← inspect p f a (trace a n (d+1)) k s
    emit (d,site,k,v.next)
    match v.next with
    | none => lift (guard xs.isEmpty); return v
    | some u =>
      let b ← trace a n d xs u
      return ⟨b.next,v.exits ++ b.exits⟩

theorem projected (a : Action) (n d : Nat) :
    project (trace p f a n d) = scanWith (route p f a) n := by
  induction n generalizing d with
  | zero => funext b s; rfl
  | succ n ih =>
    funext b s
    cases b with
    | nil => rfl
    | cons stmt xs =>
      obtain ⟨k,site,span⟩ := stmt
      have tail (u : St) : erase (trace p f a n d xs u) =
          scanWith (route p f a) n xs u := by rw [← ih d]; rfl
      simp only [project,trace,sequenced,lifted,emitted,inspected,ih,scanWith,
        route,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      rw [Option.bind_assoc]
      congr 1
      funext z
      congr 1
      funext v
      cases v.next <;> simp only [sequenced,lifted,ready,tail,Option.bind_eq_bind]

#print axioms branched
#print axioms inspected
#print axioms projected
end Makoto.S1.ValidatorBridge.Flow.Joins.Nested
