import HostFlowDynamicVecContracts

/-! Actual execution at the sufficient cost. Shorter budgets may reach
    the ordinary limit, while larger budgets must establish the postcondition.
    A companion scalar helper can drop its vector before returning. -/
namespace Makoto.S1.HostReserve.StaticVec.Elements
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable [Raw.Full.Goal.Meaning] {obs : Obs} {p : Schema.Program} {f : Func}
  {a : VC.Input} {code : Block} {limit : Bool} {bytes : List UInt8}

theorem generated (index : p.fns[a.fid]? = some f) (body : f.body = some code)
    (decl : Calls.declared p f = true) (line : scan p f (Static.begin f) none code = true)
    (good : Static.Admissible p f a.args) (post : ∀ v s, OnlyStorage v → Raw.Full.Goal.Promises p f a.args s v)
    (time : code.length ≤ a.budget.steps) (depth : 0 < a.budget.depth) :
    VC.Package.goals p a obs limit (VC.Package.promises a.args) := by
  let c : Config Window := ⟨Raw.start machine a.fid code,[],0⟩
  let store : Store := ⟨a.args ++ List.replicate (f.locals.length - a.args.length) empty,[],[]⟩
  let fuel := VC.Bound.threshold a.budget
  let request := VC.Bound.atFuel a fuel
  have initial : beginAt machine p a.fid = some c := by simp [beginAt,index,body,c]
  have prep : Calls.prepare p f a.args = some store := StaticFlow.initialized decl good
  obtain ⟨standing,frame,long,_⟩ := StaticFlow.preparedFrame decl index prep a.budget a.input
  refine ⟨depth,f,c,store,index,initial,prep,VC.every.mpr (fun oracle tape => ?_)⟩
  let s := VC.attach (VC.boot request f store) tape
  have sync : Calls.Synced a.budget c s.host.calls := Calls.bootSynced depth initial
  have stock : s.stock.length = fuel := List.length_range'
  have enough : code.length ≤ fuel := by unfold fuel VC.Bound.threshold; omega
  have room : c.ticks+code.length ≤ a.budget.steps := by simpa [c] using time
  change VC.accept limit (VC.Bound.visiblePost (VC.Package.promises a.args) p f)
    (drive machine (HostReserve.engine obs oracle) p f a.budget fuel c s)
  obtain ⟨out,ran,elems⟩ :=
    run (s := s) decl standing frame long sync rfl rfl (machine.init code) line (by intro j h; contradiction) room
      enough (Nat.le_of_eq stock.symm) oracle
  rw [ran]
  exact post _ _ elems

def Table (p : Schema.Program) :=
  ∀ (i : Nat) (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args →
      Calls.declared p f = true ∧
      ((scan p f (Static.begin f) none code = true ∧
        ∀ v s, OnlyStorage v → Raw.Full.Goal.Promises p f args s v) ∨
       (Line.scan p f (Static.begin f) none code = true ∧ StaticBox.Series.Clauses p f args))

theorem cover (table : Table p) (index : p.fns[a.fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f a.args) (pre : Raw.Full.Goal.Requires p f a.args)
    (time : code.length ≤ a.budget.steps) (depth : 0 < a.budget.depth) :
    VC.Package.goals p a obs limit (VC.Package.promises a.args) := by
  obtain ⟨decl,chosen⟩ := table _ _ _ index body _ good pre
  rcases chosen with ⟨line,post⟩|⟨line,post⟩
  · exact generated index body decl line good post time depth
  exact Line.generated index body decl line good post time depth

theorem goals (ok : Table p) (next : Nat) : VC.Package.AllGoals p next := by
  intro i f code idx body args good pre input
  constructor
  · intro b pos obs world
    let a : VC.Input := ⟨i,args,b,0,next,world,input⟩
    apply VC.Bound.exactCheck.mpr
    apply VC.Bound.cover (a := a) code.length
    intro steps time
    exact cover (a := VC.Bound.atSteps a steps) ok idx body good pre time pos
  · intro _
    refine ⟨1,code.length,?_⟩
    intro b pos _ time obs world
    exact cover ok idx body good pre time pos

#print axioms generated
#print axioms goals
end Makoto.S1.HostReserve.StaticVec.Elements
