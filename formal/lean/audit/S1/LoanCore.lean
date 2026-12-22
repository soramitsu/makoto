import LoanReplies
import Instructions

/-!
Projection of a bounded sequence of checked Core local instructions,
one ordinary call and a no-result return. Use the same executable local
semantics as Instructions and the typed argument decoder in MixedArgs.
-/

namespace Makoto.S1.Loans.Regions.Core

private def operand : Schema.Operand → Option Operand
  | .Copy n => some (.copy n)
  | .Move n => some (.move n)
  | .Const (.Int text carrier) => do
    let n : Nat := text.toList.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
    let ty := Mixed.machine carrier
    guard (toString n == text && decide (ty.Fits n))
    return .const (.num ty n)
  | _ => none

def instruction : Schema.StmtKind → Option Local
  | .BoundsCheck dst arg p => return .bounds dst (← operand arg) (Mixed.place p)
  | .RangeCheck p lo hi l h => return .range (Mixed.place p) (← operand lo) (← operand hi) l h
  | .Let dst (.Load p) => some (.bind dst (.load (Mixed.place p)))
  | .Assign p arg => return .assign (Mixed.place p) (← operand arg)
  | _ => none

abbrev Locals := List (Nat × Local)

def localsOnly : List Schema.Stmt → Option Locals
  | [] => some []
  | stmt :: rest => return (stmt.site,← instruction stmt.kind) :: (← localsOnly rest)

structure Routine where
  caller : Nat
  setup : Locals
  plan : Mixed.Plan
  helper : Locals

private def beforeReturn (f : Schema.Func) : Option (List Schema.Stmt) := do
  guard (!f.mayDiverge && f.intrinsic.isNone && f.effects.isEmpty)
  let .Unit := f.ret | none
  let body ← f.body
  let ⟨.Return none,_,_⟩ :: rev := body.reverse | none
  return rev.reverse

/-- Both code paths are straight-line. The helper cannot issue another
    call, and every executed local instruction has a supported shape. -/
def routine (p : Schema.Program) (i : Nat) : Option Routine := do
  let body ← beforeReturn (← p.fns[i]?)
  let call :: rev := body.reverse | none
  let plan ← Mixed.atCall p call
  let helper ← beforeReturn (← p.fns[plan.id]?)
  return ⟨i,← localsOnly rev.reverse,plan,← localsOnly helper⟩

def run (id : Nat) : Locals → Frame → Option Frame
  | [], s => some s
  | (site,cmd) :: rest, s => do
    let .ok t := execute ⟨id,site⟩ s cmd | none
    run id rest t

def Routine.prepare (code : Routine) (s : Frame) : Option (Frame × Frame) := do
  Mixed.prepare (← run code.caller code.setup s) code.plan

def Routine.invoke (code : Routine) (s : Frame) : Option (Frame × Frame) := do
  let (saved,entry) ← code.prepare s
  return (saved,← run code.plan.id code.helper entry)

def Routine.resume (code : Routine) (s : Frame) (order : List Loan) : Option Frame := do
  let (saved,out) ← code.invoke s
  Mixed.finish {code.plan with loans := order} saved out .unit

variable {code : Routine} {s saved entry out : Frame}

theorem Routine.confluent (started : code.prepare s = some (saved,entry))
    (returned : run code.plan.id code.helper entry = some out)
    (replies : Replies code.plan.loans entry out) :
    ∃ t, Shape saved t ∧
      (∀ l ∈ code.plan.loans, l.exclusive = true → read t l = out l.formal) ∧
      ∀ gs, code.plan.loans.Perm gs → code.resume s gs = some (Mixed.result code.plan t .unit) := by
  obtain ⟨_,_,prepared⟩ := Option.bind_eq_some_iff.mp started
  obtain ⟨t,shape,reads,orders⟩ := replies.finish prepared .unit
  refine ⟨t,shape,reads,fun gs perm => ?_⟩
  simp [Routine.resume,Routine.invoke,started,returned]
  exact orders gs perm

theorem Routine.agrees (started : code.prepare s = some (saved,entry))
    (returned : run code.plan.id code.helper entry = some out)
    (replies : Replies code.plan.loans entry out)
    {gs : List Loan} (perm : code.plan.loans.Perm gs) :
    code.resume s gs = code.resume s code.plan.loans := by
  obtain ⟨_,_,_,orders⟩ := Routine.confluent started returned replies
  rw [orders gs perm,orders _ (.refl _)]

end Makoto.S1.Loans.Regions.Core
