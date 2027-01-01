import HostHeapAcyclicRun

/-! Derive the original allocation VC without assuming success or a
    termination argument supplied by the caller. A body explicitly
    permitted to diverge can instead use the all-fuel safety rule when
    it has no postconditions. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {f : Func}
    {obs : Obs} {code : Block} {n d : Nat} {a : VC.Input}

theorem generatedNamed (index : p.fns[a.fid]? = some f) (fn : f.body = some code)
    (shape : cost p d code = some n) (ok : Borrow.Function obs p f (n+1))
    (good : Static.Admissible p f a.args)
    (labels : a.args.all (Full.Value.every label) = true)
    (claims : Clauses p f a.args) (enough : a.budget = budget n) :
    VC.Package.goals p a obs false (VC.Package.promises a.args) := by
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) Full.empty,[],[]⟩
  have start : beginAt machine p a.fid = some c := by simp [beginAt,index,fn,c]
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized ok.1 good
  have time : a.budget.steps = n+1 := by rw [enough];rfl
  have depth : a.budget.depth = n+2 := by rw [enough];rfl
  have pos : 0 < a.budget.depth := by omega
  let fuel := VC.Bound.threshold a.budget
  have stock : n+1 ≤ fuel := by unfold fuel VC.Bound.threshold;omega
  refine ⟨pos,f,c,store,index,start,prep,VC.every.mpr (fun oracle tape => ?_)⟩
  let req := VC.actual (VC.Bound.atFuel a fuel) oracle tape
  obtain ⟨out,run,post⟩ := executesNamed (req := req) index fn shape ok good labels claims
    (Nat.le_of_eq time.symm) (Nat.le_of_eq depth.symm) stock
  simp only [HostReserve.enter,req,VC.actual,VC.Bound.atFuel,Nat.ne_of_gt pos,ite_false,
    index,start,prep] at run
  change VC.accept false (VC.Bound.visiblePost (VC.Package.promises a.args) p f)
    (drive machine (HostReserve.engine obs oracle) p f a.budget fuel c (HostBox.start req f store))
  change drive machine (HostReserve.engine obs oracle) p f a.budget fuel c
    (HostBox.start req f store) = .success out at run
  rw [run]
  exact post

theorem generated (index : p.fns[a.fid]? = some f) (fn : f.body = some code)
    (shape : cost p d code = some n) (ok : Borrow.Function obs p f (n+1))
    (good : Static.Admissible p f a.args) (types : signature p f = true)
    (claims : Clauses p f a.args) (enough : a.budget = budget n) :
    VC.Package.goals p a obs false (VC.Package.promises a.args) :=
  generatedNamed index fn shape ok good (arguments types good) claims enough

theorem safe (index : p.fns[a.fid]? = some f) (good : Static.Admissible p f a.args)
    (types : signature p f = true) (ok : ∀ n, Borrow.Function obs p f n)
    (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (plain : f.ensures.isEmpty = true) (pos : 0 < a.budget.depth) :
    VC.Package.goals p a obs true (VC.Package.promises a.args) := by
  let b := VC.Bound.atFuel a (VC.Bound.threshold a.budget)
  obtain ⟨positive,g,c,t,slot,init,prep,result⟩ := VC.functionIff.mp
    (Borrow.anyDepth (input := b) index (ok _) good (arguments types good) decl hosts pos)
  cases Option.some.inj (index.symm.trans slot)
  refine VC.functionIff.mpr ⟨positive,f,c,t,index,init,prep,fun oracle tape => ?_⟩
  have ans := result oracle tape
  dsimp only at ans ⊢
  cases hit : HostReserve.enter p (VC.actual b oracle tape) with
  | rejected => rw [hit] at ans;exact ans
  | success =>
    rw [hit] at ans
    refine ⟨ans.1,?_,ans.2.2⟩
    change Raw.Full.Goal.Promises p f a.args _ _
    intro c mem
    rw [List.isEmpty_iff.mp plain] at mem
    contradiction

#print axioms generatedNamed
#print axioms generated
#print axioms safe
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
