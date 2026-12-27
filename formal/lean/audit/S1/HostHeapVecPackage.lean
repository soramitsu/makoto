import HostHeapVecLineRun
import HostHeapSeriesGoals

/-! Check each body independently as a vector computation or a sequence
    of allocation edges. No condition on the representation of external
    vectors is added to source admissibility. -/
namespace Makoto.S1.HostReserve.StaticVec.Line
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable [Raw.Full.Goal.Meaning] {obs : Obs} {p : Schema.Program} {f : Func}
  {a : VC.Input} {code : Block} {limit : Bool} {bytes : List UInt8}

theorem generated (index : p.fns[a.fid]? = some f) (body : f.body = some code)
    (decl : Calls.declared p f = true) (line : scan p f (Static.begin f) none code = true)
    (good : Static.Admissible p f a.args) (post : StaticBox.Series.Clauses p f a.args)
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
  obtain ⟨out,ran,_,_,_,_,typed,lengths⟩ :=
    run (s := s) decl standing frame long sync rfl rfl (machine.init code) line rfl room
      enough (Nat.le_of_eq stock.symm) oracle
  rw [ran]
  exact post _ _ typed lengths

/-- The two coordinates are the sufficient depth and step bound. -/
def bounds (p : Schema.Program) (f : Func) (code : Block) : Option (Nat × Nat) :=
  if Calls.declared p f && scan p f (Static.begin f) none code then some (1,code.length)
  else (StaticBox.Series.measure p f).map fun cost => (StaticBox.Series.depthFor code cost,cost)

theorem cover {depth cost : Nat}
    (index : p.fns[a.fid]? = some f) (body : f.body = some code)
    (ok : bounds p f code = some (depth,cost)) (good : Static.Admissible p f a.args)
    (post : StaticBox.Series.Clauses p f a.args) (time : cost ≤ a.budget.steps)
    (pos : 0 < a.budget.depth) (need : limit = false → depth ≤ a.budget.depth) :
    VC.Package.goals p a obs limit (VC.Package.promises a.args) := by
  unfold bounds at ok
  split at ok
  · rename_i checked
    cases ok
    obtain ⟨decl,line⟩ := Bool.and_eq_true_iff.mp checked
    exact generated index body decl line good post time pos
  · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at ok
    obtain ⟨k,measured,rfl,rfl⟩ := ok
    exact StaticBox.Series.generate index body measured good post time pos need

def Table (p : Schema.Program) :=
  ∀ (i : Nat) (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    ∃ depth cost, bounds p f code = some (depth,cost) ∧
      ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args →
        StaticBox.Series.Clauses p f args

theorem goals (ok : Table p) (next : Nat) : VC.Package.AllGoals p next := by
  intro i f code idx body args good pre input
  obtain ⟨depth,cost,checked,post⟩ := ok i f code idx body
  have clauses := post args good pre
  constructor
  · intro b pos obs world
    let a : VC.Input := ⟨i,args,b,0,next,world,input⟩
    apply VC.Bound.exactCheck.mpr
    apply VC.Bound.cover (a := a) cost
    intro steps time
    exact cover (a := VC.Bound.atSteps a steps) idx body checked good clauses time pos
      (by intro h; contradiction)
  · intro _
    refine ⟨depth,cost,?_⟩
    intro b pos room time obs world
    exact cover idx body checked good clauses time pos (fun _ => room)

def accepts (p : Schema.Program) : Bool :=
  p.fns.all fun f => match f.body with
    | none => true
    | some code => f.requires.isEmpty && f.ensures.isEmpty && (bounds p f code).isSome

theorem table (ok : accepts p = true) : Table p := by
  intro i f code idx body
  have checked := List.all_eq_true.mp ok f (List.mem_of_getElem? idx)
  simp only [body,Bool.and_eq_true,List.isEmpty_iff,Option.isSome_iff_exists,
    Prod.exists] at checked
  obtain ⟨⟨_,none⟩,depth,cost,scanOk⟩ := checked
  refine ⟨depth,cost,scanOk,?_⟩
  intro args _ _ m v _ _ c member
  simp [none] at member

def verify (bytes : List UInt8) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (accepts p = true)
  return p

theorem fromBytes (ok : verify bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,read,_,yes,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,fun n => ⟨goals (table yes) n,VC.Package.equivalent.mp (goals (table yes) n)⟩⟩

#print axioms fromBytes
end Makoto.S1.HostReserve.StaticVec.Line
