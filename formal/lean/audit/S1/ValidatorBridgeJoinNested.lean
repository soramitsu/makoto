import ValidatorBridgeJoinLoops

/-! A block validator with the first-place merge at every control
    transfer. Recursion depth bounds the validation walk. Exhaustion,
    unsupported input and disagreement about index evidence all
    reject before entry. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Static

abbrev Check := Block → St → Option Out
abbrev Checked (p : Schema.Program) (f : Func) (check : Check) :=
  ∀ code, Refines (check code) (Static.block p f code)

variable (p : Schema.Program) (f : Func)

def checkArms (check : Check) (arms : List SwitchArm) (moved : Bool) (t : Ty) (s : St) :=
  arms.mapM fun arm => do
    let u ← arrive p f moved t s arm.pattern
    check arm.body u

abbrev Action := StmtKind → St → Option Out

/-- Only the straight-line rules are supplied by the caller. -/
def inspectWith (fallback : Action) (check : Check) : StmtKind → St → Option Out
  | .If c yes no,st => do
    let (t,u) ← operand p f st c
    guard (t = .Bool)
    let a ← check yes u
    let b ← check no u
    let found ← gather (a.next.toList ++ b.next.toList)
    return ⟨found,a.exits ++ b.exits⟩
  | .Switch o as,st => do
    let (t,u) ← operand p f st o
    guard (exhaustive p t (as.map (·.pattern)))
    let moved := match o with | .Move _ => true | _ => false
    let all ← checkArms p f check as moved t u
    let found ← gather (all.filterMap (·.next))
    return ⟨found,all.flatMap (·.exits)⟩
  | .While head cond _ _ body _,st => do
    let r ← iterate (round p f (check head) cond (check body)) (patience f) st
    let found ← gather r.leave
    return ⟨found,r.outs⟩
  | k,st => fallback k st

abbrev inspect := inspectWith p f (Static.action p f)

def scanWith (visit : Check → Action) : Nat → Check
  | 0,_,_ => none
  | _+1,[],s => some ⟨some s,[]⟩
  | n+1,⟨k,_,_⟩::xs,s => do
    let a ← visit (scanWith visit n) k s
    match a.next with
    | none => guard xs.isEmpty; return a
    | some u =>
      let b ← scanWith visit n xs u
      return ⟨b.next,a.exits ++ b.exits⟩

abbrev scan := scanWith (inspect p f)

variable {p f} {check : Check}

theorem armsOf (same : Checked p f check) (as : List SwitchArm) (moved : Bool) (t : Ty) :
    Refines (checkArms p f check as moved t) (Static.arms p f as moved t) := by
  induction as with
  | nil => intro _ _ ok; exact ok
  | cons arm rest ih =>
    obtain ⟨pat,code⟩ := arm
    intro st result ok
    simp only [checkArms,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,⟨u,found,test⟩,xs,tail,done⟩ := ok
    simp only [Static.arms,Static.arm,Option.bind_eq_bind,Option.bind_eq_some_iff]
    exact ⟨x,⟨u,found,same code test⟩,xs,ih tail,done⟩

theorem inspected (same : Checked p f check) (k : StmtKind) :
    Refines (inspect p f check k) (Static.action p f k) := by
  intro st result ok
  cases k <;> try exact ok
  all_goals
    simp only [inspect,inspectWith,Static.action,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,
      Option.pure_def,Option.some.injEq,Prod.exists] at ok ⊢
  case If cond yes no =>
    obtain ⟨t,u,get,v,ty,a,one,b,two,found,joined,rfl⟩ := ok
    exact ⟨t,u,get,v,ty,a,same yes one,b,same no two,by rw [gathered joined]⟩
  case Switch o as =>
    obtain ⟨t,u,get,v,ty,outs,run,found,joined,rfl⟩ := ok
    exact ⟨t,u,get,v,ty,outs,armsOf same as _ t run,by rw [gathered joined]⟩
  case While head cond inv dec body label =>
    obtain ⟨r,loop,found,joined,rfl⟩ := ok
    exact ⟨r,iterated (roundOf (same head) (same body)) loop,by rw [gathered joined]⟩

theorem scanned {n : Nat} : Checked p f (scan p f n) := by
  induction n with
  | zero => intro _ _ _ ok; cases ok
  | succ n ih =>
    intro code st result ok
    cases code with
    | nil => exact ok
    | cons x xs =>
      obtain ⟨k,site,span⟩ := x
      simp only [scan,scanWith,Static.block,Static.stmt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨a,first,tail⟩ := ok
      refine ⟨a,inspected ih k first,?_⟩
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
end Makoto.S1.ValidatorBridge.Flow.Joins
