import HostMixedProgress

/-! Relate the package's semantic judgment to actual requests.
    Every non-parent row still comes from the checked declarations.
    Shallow invocations use the separately proved resource cutoffs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

variable {a : HostReserve.VC.Input} {obs : Machine.Obs} {M : Meaning}

def Awake (a : HostReserve.VC.Input) :=
  a.fid = 10 ∧ a.args = [] ∧ 1 < a.budget.depth ∧ 1 < a.budget.steps ∧ 1 < a.fuel

def Accepted [Meaning] (bs : List UInt8) (p : Schema.Program) (drivers : Drivers)
    (f : Func) (a : HostReserve.VC.Input) (obs : Machine.Obs) (rs : Machine.Tape obs) : Prop :=
  ∀ o, let req := actual a o rs
       Coverage.Result p req f (drivers obs a) true (Dispatch.read bs req)

def Requests [Meaning] (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ f, p.fns[10]? = some f → ∀ a, Awake a → ∀ obs rs,
    Accepted bs p drivers f a obs rs

theorem requests (ok : entryShape p = true)
    (all : ∀ n, @Coverage.Correct M bs p n drivers) : @Requests M bs p drivers := by
  intro f slot a active obs rs o
  letI : Meaning := M
  obtain ⟨_,params,pre,_,⟨code,body⟩,_⟩ := shape ok slot
  obtain ⟨i,args,b,fuel,next,w,input⟩ := a
  obtain ⟨rfl,rfl,depth,_,_⟩ := active
  have legal : Static.Admissible p f [] := by constructor <;> simp [params]
  have req : Requires p f [] := by simp [Requires,Within,pre]
  obtain ⟨_,_,_,result⟩ := (all next 10 f code slot body [] legal req input).1
    b (Nat.lt_trans Nat.zero_lt_one depth) obs w fuel
  exact result o rs

theorem valid (dec : Raw.decodeAll bs = some p) (ready : check p = true)
    (slot : p.fns[10]? = some f) (id : a.fid = 10) (args : a.args = [])
    (depth : 0 < a.budget.depth) (tested : @Requests M bs p drivers) :
    @Coverage.Valid obs M bs p a f (drivers obs a) true := by
  letI : Meaning := M
  obtain ⟨g,t,h⟩ := inspected ready slot
  by_cases tiny : a.budget.depth ≤ 1 ∨ a.budget.steps ≤ 1 ∨ a.fuel ≤ 1
  · exact Coverage.ordinary dec (safe h id args depth tiny)
  obtain ⟨i,span,rest,body⟩ := h.initial
  refine ⟨cursor i span rest,t,⟨depth,id.symm ▸ slot,?_,?_⟩,?_⟩
  · simp [Raw.beginAt,id,slot,body,cursor]
  · rw [args,h.ready]
  · intro o rs
    exact tested f slot a ⟨id,args,by omega,by omega,by omega⟩ obs rs o

theorem sufficient (ok : echo bs = some p) (ready : check p = true)
    (tested : ∀ m, Raw.Full.Goal.Follows p m → @Requests m bs p drivers) :
    Certified bs p drivers := by
  obtain ⟨dec,seen,entry⟩ := checked ok
  obtain ⟨_,_,_,model,results⟩ := Package.Echo.inspected seen
  refine ⟨Raw.uniqueAt dec,model,?_⟩
  intro m eqs
  letI : Meaning := m
  obtain ⟨decl,boundary⟩ := results m eqs
  refine ⟨decl,?_⟩
  intro next i f code slot body args admissible pre input
  by_cases main : i = 10
  · subst i
    obtain ⟨_,params,_,_,_,partialFn⟩ := shape entry slot
    have none : args = [] := List.length_eq_zero_iff.mp (by rw [admissible.count,params]; rfl)
    subst args
    refine ⟨?_,fun no => by simp [partialFn] at no⟩
    intro b depth obs w fuel
    exact valid dec ready slot rfl rfl depth (tested m eqs)
  · obtain ⟨safety,total⟩ := outside boundary main f code slot body args admissible pre input
    refine ⟨fun b pos obs w k => Coverage.sound dec (safety b pos obs w k),?_⟩
    intro must
    obtain ⟨d,s,finish⟩ := total must
    exact ⟨d,s,fun b pos high long obs w k room =>
      Coverage.sound dec (finish b pos high long obs w k room)⟩

#print axioms requests
#print axioms valid
#print axioms sufficient
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
