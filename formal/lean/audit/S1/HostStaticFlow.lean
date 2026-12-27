import HostStackBorrow
import HostConsoleRule
import HostStaticSequence
import DataCallStep

/-! Structural pass over a single host-calling function. Its ordinary
    control flow uses the static checker’s join, loop and arm rules.
    A direct call must name an allowed function without exclusive parameters. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable (p : Schema.Program) (f : Func) (allows : Nat → Bool)

mutual
def stmt : Stmt → St → Option Out
  | ⟨k,_,_⟩,st => do
    guard (Calls.gentle f k)
    action k st
def action : StmtKind → St → Option Out
  | .If c yes no,st => do
    let (t,u) ← Static.operand p f st c
    guard (t = .Bool)
    let a ← block yes u
    let b ← block no u
    return ⟨meet (a.next.toList ++ b.next.toList),a.exits ++ b.exits⟩
  | .Switch o as,st => do
    let (t,u) ← Static.operand p f st o
    guard (exhaustive p t (as.map (·.pattern)))
    let moved := match o with | .Move _ => true | _ => false
    let all ← arms as moved t u
    return ⟨meet (all.filterMap (·.next)),all.flatMap (·.exits)⟩
  | .While head cond _ _ body _,st => do
    let r ← settle (round p f (block head) cond (block body)) (patience f) st
    return ⟨meet r.leave,r.outs⟩
  | .Break d,st => some ⟨none,[(true,d,st)]⟩
  | .Continue d,st => some ⟨none,[(false,d,st)]⟩
  | .Unreachable,_ => some ⟨none,[]⟩
  | .Return none,st => do
    guard (f.ret = .Unit ∧ Calls.leave p f st)
    return ⟨none,[]⟩
  | .Return (some o),st => do
    let (t,u) ← Static.operand p f st o
    guard (t = f.ret ∧ f.ret ≠ .Unit ∧ Calls.leave p f u)
    return ⟨none,[]⟩
  | k@(.Assign ..),st => (Calls.atomic Calls.values p f st k).map (⟨some ·,[]⟩)
  | k@(.Call dst (.Fn i) args ghosts),st =>
    if Machine.marked p k then (StaticSite.instruction p f (Calls.viewsOf f) st k).map (⟨some ·,[]⟩)
    else if console p f st dst i args ghosts then some ⟨some st,[]⟩
    else do
      guard (allows i)
      let g ← p.fns[i]?
      guard (g.body.isSome && g.intrinsic.isNone)
      let u ← Calls.callee borrow p f st dst i args ghosts
      return ⟨some u,[]⟩
  | k,st => (StaticSite.instruction p f (Calls.viewsOf f) st k).map (⟨some ·,[]⟩)
def block : Block → St → Option Out
  | [],st => some ⟨some st,[]⟩
  | x::xs,st => do
    let a ← stmt x st
    match a.next with
    | none => guard xs.isEmpty; return a
    | some u =>
      let b ← block xs u
      return ⟨b.next,a.exits ++ b.exits⟩
def arms : List SwitchArm → Bool → Schema.Ty → St → Option (List Out)
  | [],_,_,_ => some []
  | x::xs,moved,t,st => do
    let a ← arm x moved t st
    let r ← arms xs moved t st
    return a::r
def arm : SwitchArm → Bool → Schema.Ty → St → Option Out
  | ⟨pat,body⟩,moved,t,st => do
    let u ← arrive p f moved t st pat
    block body u
end

def accepts : Bool :=
  Calls.declared p f && match f.body with
    | some code => match block p f allows code (Static.begin f) with
      | some ⟨none,[]⟩ => true
      | _ => false
    | none => false

def function : Bool := accepts p f (fun _ => false)

def ClosedCalls (p : Schema.Program) (allows : Nat → Bool) : Prop :=
  ∀ i, allows i = true → ∀ g, p.fns[i]? = some g → accepts p g allows = true

theorem functionParts {allows : Nat → Bool} {p : Schema.Program} {f : Func} (ok : accepts p f allows = true) :
    f.params.length ≤ f.locals.length ∧ Closed p f ∧ Calls.signature f = true ∧
    ∃ code, f.body = some code ∧ block p f allows code (Static.begin f) = some ⟨none,[]⟩ := by
  obtain ⟨decl,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨enough,ty,frame⟩ := Calls.declaredParts decl
  split at last <;> try contradiction
  rename_i code body
  split at last <;> try contradiction
  rename_i eq
  exact ⟨enough,ty,by simp [Calls.signature,body,frame],code,body,eq⟩

#print axioms functionParts
end Makoto.S1.HostLive.StaticFlow
