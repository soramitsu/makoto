import DataStreamRangeReturn

/-! An open comparison alone is inconclusive. A decoded invocation
    returning a number outside its own interval or reaching a fault
    other than a resource limit refutes the whole regenerated packet. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

def violation (lo hi : Int) : Calls.Result → Bool
  | .success out =>
    match out.value with
    | .node (.number z _) [] => decide (z < lo ∨ hi < z)
    | _ => false
  | .rejected .limit .. => false
  | .rejected .. => true

def counterexample (bs : List UInt8) (width : IntTy) (lo hi : Int)
    (input : Oracle) (b : Budget) (n : Nat) : Option (Schema.Program × Packet) := do
  let (p,t) ← Control.inspect bs
  let i ← p.entry
  let f ← p.fns[i]?
  guard (f.body.isSome && f.params.isEmpty && f.requires.isEmpty &&
    decide (f.ret = .Int width) && f.ensures.any (within width lo hi))
  guard (violation lo hi (streamedEntry bs i [] b n input))
  return (p,t)

variable {p : Schema.Program} {i : Nat} {code : Block} {f : Func}
    {bs : List UInt8} {t : Packet} {width : IntTy} {lo hi : Int}
    {b : Budget} {n : Nat} {input : Oracle}

theorem refutes [Meaning] (index : p.fns[i]? = some f) (body : f.body = some code)
    (args : f.params = []) (pre : f.requires = []) (ret : f.ret = .Int width)
    (claim : f.ensures.any (within width lo hi) = true)
    (hit : violation lo hi (Calls.enter p i [] b n input) = true) :
    ¬ Goal.Package.Correct p := by
  intro correct
  have adm : Static.Admissible p f [] := by constructor <;> simp [args]
  have req : Requires p f [] := by simp [Requires,Within,pre]
  rcases (correct i f code [] input index body adm req).1 b n with
    ⟨out,run,post,safe⟩|⟨site,ticks,cut⟩
  · obtain ⟨z,lower,upper,shape⟩ := resultBound index ret claim post safe
    simp [run,violation,shape,Full.number] at hit
    omega
  rw [cut] at hit
  contradiction

theorem refuted (ok : counterexample bs width lo hi input b n = some (p,t)) :
    Control.inspect bs = some (p,t) ∧ generate p = some t ∧ ¬ Generated.AllGoals p t ∧
    ∀ rounds, verify bs rounds = none := by
  simp only [counterexample,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,guarded,Bool.and_eq_true,
    List.isEmpty_iff,Option.isSome_iff_exists,decide_eq_true_eq] at ok
  obtain ⟨p,t,checked,i,_,f,index,_,⟨⟨⟨⟨⟨code,body⟩,args⟩,pre⟩,ty⟩,claim⟩,_,hit,rfl,rfl⟩ := ok
  obtain ⟨read,_,gen,checks,_⟩ := Control.read checked
  obtain ⟨m,eqs⟩ := (Generated.table gen checks).1
  letI : Meaning := m
  rw [streamedEntry,read] at hit
  have wrong : ¬ Generated.AllGoals p t := fun goals =>
    refutes index body args pre ty claim hit (((Control.packets checked goals).1 m eqs).1)
  refine ⟨checked,gen,wrong,?_⟩
  intro rounds
  cases pass : verify bs rounds with
  | none => rfl
  | some z =>
    obtain ⟨_,_⟩ := z
    obtain ⟨same,goals⟩ := verified pass
    cases Option.some.inj (same.symm.trans checked)
    exact (wrong goals).elim

#print axioms refutes
#print axioms refuted
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
