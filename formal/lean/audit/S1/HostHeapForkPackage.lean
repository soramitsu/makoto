import HostHeapForkEntry
import HostHeapAcrossPackage

/-! For each body the worst-case branch bounds supply one sufficient
    rectangle of step and call budgets. Carry the verified source
    promises through all smaller and larger budgets. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Across (Bound sameLength loanPost)

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {f : Func} {a : VC.Input}
  {bytes : List UInt8} {obs : Obs} {n : Nat} {cost : Bound} {code : Block}

theorem generateRoute (read : Raw.decodeAll bytes = some p)
    (index : p.fns[a.fid]? = some f) (fn : f.body = some code)
    (ok : Supported p f cost) (good : Static.Admissible p f a.args)
    (post : Series.Clauses p f a.args ∨ f.ensures.all (sameLength f) = true)
    (time : cost.ticks ≤ a.budget.steps) (depth : cost.depth ≤ a.budget.depth) :
    VC.Package.goals p a obs false (VC.Package.promises a.args) := by
  have routes := ok
  obtain ⟨r,⟨decl,_,_⟩,bound⟩ := ok
  have pos : 0 < a.budget.depth := by
    rw [← bound] at depth
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) depth
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) Full.empty,[],[]⟩
  have initial : Raw.beginAt machine p a.fid = some c := by simp [Raw.beginAt,index,fn,c]
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized decl good
  let fuel := VC.Bound.threshold a.budget
  let input := VC.Bound.atFuel a fuel
  have enough : 2*cost.ticks ≤ fuel+1 := by unfold fuel VC.Bound.threshold; omega
  refine ⟨pos,f,c,store,index,initial,prep,VC.every.mpr (fun oracle tape => ?_)⟩
  let req := VC.actual input oracle tape
  obtain ⟨_,_,_,out,ran,success⟩ := entryRoute (a := req) read index routes good time depth enough
  have start : HostReserve.entry bytes req =
      drive machine (HostReserve.engine obs oracle) p f a.budget fuel c (HostBox.start req f store) := by
    simp only [HostReserve.entry,read,HostReserve.enter,req,VC.actual,input,VC.Bound.atFuel,
      Nat.ne_of_gt pos,ite_false,index,initial,prep]
  change VC.accept false (VC.Bound.visiblePost (VC.Package.promises a.args) p f)
    (drive machine (HostReserve.engine obs oracle) p f a.budget fuel c (HostBox.start req f store))
  rw [← start,ran]
  rcases post with clauses|loans
  · exact clauses _ _ success.result success.lengths
  · exact loanPost good success.lengths success.intact loans

theorem generate (read : Raw.decodeAll bytes = some p)
    (index : p.fns[a.fid]? = some f) (fn : f.body = some code)
    (ok : measure p f n = some cost) (good : Static.Admissible p f a.args)
    (post : Series.Clauses p f a.args ∨ f.ensures.all (sameLength f) = true)
    (time : cost.ticks ≤ a.budget.steps) (depth : cost.depth ≤ a.budget.depth) :
    VC.Package.goals p a obs false (VC.Package.promises a.args) := by
  exact generateRoute read index fn (supported ok) good post time depth

def Accepted (p : Schema.Program) :=
  ∀ (i : Nat) (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    ∃ cost, Supported p f cost ∧
      ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args →
        Series.Clauses p f args ∨ f.ensures.all (sameLength f) = true

theorem complete (read : Raw.decodeAll bytes = some p)
    (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (ok : Accepted p) (next : Nat) : VC.Package.AllGoals p next := by
  intro i f code idx fn args good pre input
  obtain ⟨cost,okCost,clauses⟩ := ok i f code idx fn
  let atCost := fun w => (⟨i,args,⟨cost.ticks,cost.depth⟩,0,next,w,input⟩ : VC.Input)
  have rectangle (obs : Obs) (world : Effects.World) (b : Budget) (pos : 0 < b.depth) :=
    VC.Depth.rectangle (a := atCost world) (obs := obs)
      (post := VC.Package.promises args) decl hosts (VC.Depth.promises args)
      (generateRoute read idx fn okCost good (clauses args good pre) (Nat.le_refl _) (Nat.le_refl _)) b pos
  constructor
  · intro b pos obs world
    exact VC.Bound.exactCheck.mpr (rectangle obs world b pos).1
  · intro _
    refine ⟨cost.depth,cost.ticks,?_⟩
    intro b pos depth time obs world
    exact VC.Bound.exactCheck.mpr ((rectangle obs world b pos).2 depth time)

def Table (p : Schema.Program) :=
  ∀ (i : Nat) (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    ∃ n cost, measure p f n = some cost ∧
      ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args →
        Series.Clauses p f args ∨ f.ensures.all (sameLength f) = true

theorem goals (read : Raw.decodeAll bytes = some p)
    (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (ok : Table p) (next : Nat) : VC.Package.AllGoals p next := by
  apply complete read decl hosts _ next
  intro i f code idx fn
  obtain ⟨n,cost,check,clauses⟩ := ok i f code idx fn
  exact ⟨cost,supported check,clauses⟩

/-- Each executable body needs a bounded control tree and checked postconditions. -/
def accepts (p : Schema.Program) (n : Nat) : Bool :=
  Bridge.declarations p && GateRaw.Drive.bodyless p &&
    p.fns.all fun f => f.body.isNone || (f.ensures.all (sameLength f) && (measure p f n).isSome)

def verify (bytes : List UInt8) (n : Nat) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (accepts p n = true)
  return p

theorem certified (ok : verify bytes n = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,accepts,Bool.and_eq_true] at ok
  obtain ⟨p,read,_,⟨⟨decl,hosts⟩,checked⟩,rfl⟩ := ok
  have all : Table p := by
    intro i f code idx fn
    have good := List.all_eq_true.mp checked f (List.mem_of_getElem? idx)
    simp only [fn,Option.isNone_some,Bool.false_or,Bool.and_eq_true,Option.isSome_iff_exists] at good
    obtain ⟨loans,cost,scanOk⟩ := good
    exact ⟨n,cost,scanOk,fun _ _ _ => .inr loans⟩
  have run := goals read decl hosts all
  exact ⟨Raw.uniqueAt read,fun k => ⟨run k,VC.Package.equivalent.mp (run k)⟩⟩

#print axioms generateRoute
#print axioms complete
#print axioms generate
#print axioms goals
#print axioms certified

end Makoto.S1.HostReserve.StaticBox.Fork
