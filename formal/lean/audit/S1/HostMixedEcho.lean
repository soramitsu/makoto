import HostMixedEmpty

/-! An exact residual judgment for the reviewed Echo program.
    The entry takes no parameters and may diverge. Safety still
    quantifies over all budgets, observation functions and worlds. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {drivers : Drivers} {M N : Meaning}

def mainShape (f : Func) : Bool :=
  f.params.isEmpty && f.requires.isEmpty && f.ensures.isEmpty && f.body.isSome && f.mayDiverge

def entryShape (p : Schema.Program) : Bool :=
  decide (p.entry = some 10) && p.fns[10]?.any mainShape

def echo (bs : List UInt8) : Option Schema.Program := do
  let p ← Package.Echo.inspect bs
  guard (entryShape p)
  return p

theorem checked (ok : echo bs = some p) :
    Raw.decodeAll bs = some p ∧ Package.Echo.inspect bs = some p ∧ entryShape p = true := by
  simp only [echo,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,seen,_,shape,rfl⟩ := ok
  refine ⟨?_,seen,shape⟩
  simp only [Package.Echo.inspect,Package.Echo.verify,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,⟨_,decoded,_,_,rfl⟩,_,_,rfl⟩ := seen
  simpa only [EchoModel.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using decoded

theorem shape (ok : entryShape p = true) {f : Func} (hit : p.fns[10]? = some f) :
    p.entry = some 10 ∧ f.params = [] ∧ f.requires = [] ∧ f.ensures = [] ∧
      (∃ code, f.body = some code) ∧ f.mayDiverge = true := by
  simp only [entryShape,hit,Option.any_some,mainShape,decide_eq_true_eq,
    Bool.and_eq_true,List.isEmpty_iff,Option.isSome_iff_exists] at ok
  exact ⟨ok.1,ok.2.1.1.1.1,ok.2.1.1.1.2,ok.2.1.1.2,ok.2.1.2,ok.2.2⟩

def Parent [Meaning] (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ f, p.fns[10]? = some f → ∀ next input (b : Raw.Budget), 0 < b.depth → ∀ obs w fuel,
    let a : HostReserve.VC.Input := ⟨10,[],b,fuel,next,w,input⟩
    Check p a f (drivers obs a) true

theorem retain (ok : entryShape p = true) (checked : @Parent M p drivers) :
    @Parent N p drivers := by
  intro f hit next input b pos obs w fuel
  obtain ⟨_,_,pre,out,_⟩ := shape ok hit
  exact transfer pre out (checked f hit next input b pos obs w fuel)

theorem parent (ok : entryShape p = true) :
    (∀ next, @Row M p next drivers 10) ↔ @Parent M p drivers := by
  constructor
  · intro all f hit next input b pos obs w fuel
    obtain ⟨_,args,pre,_,⟨code,body⟩,_⟩ := shape ok hit
    have legal : Static.Admissible p f [] := by constructor <;> simp [args]
    have req : @Requires M p f [] := by simp [Requires,Within,pre]
    exact (all next f code hit body [] legal req input).1 b pos obs w fuel
  · intro good next f code hit _ args legal _ input
    obtain ⟨_,empty,_,_,_,partialFn⟩ := shape ok hit
    have none : args = [] := List.length_eq_zero_iff.mp (by rw [legal.count,empty]; rfl)
    subst args
    exact ⟨good f hit next input,fun impossible => by simp [partialFn] at impossible⟩

#print axioms checked
#print axioms shape
#print axioms retain
#print axioms parent
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
