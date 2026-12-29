import HostCellRunTwice
import HostCellRunThreshold
import HostCellDecisionBytes

/-! Parent entry through the second fork request on one raw trace.
    The larger allowance is selected at entry, never replenished.
    This result does not assume the second task is granted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8192

def inspect (bs : List UInt8) : Option (Schema.Program × Chain × Start × Start) := do
  let (p,s) ← Decision.inspect bs
  let (_,_,_,z,_) ← Accept.inspect p
  guard (Fuel.counted p)
  let (_,final) ← Post.validate p z (some 2)
  let f ← p.fns[10]?
  let (next,atSpawn) ← resume p f (Post.continued z (some 2) final)
  return (p,s,next,atSpawn)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {bs : List UInt8}
    {next atSpawn : Start}

def Both (p : Schema.Program) (s : Chain) (o : Heap.Oracle) (next atSpawn : Start) : Prop :=
  ∃ header launch z child stop final f, Scheduled p o s header launch z child ∧
    p.fns[10]? = some f ∧
    (∃ caller out, EchoParent.Launch.inspect p = some (caller,out)) ∧
    resume p f (Post.continued z (some 2) final) = some (next,atSpawn) ∧
    Post.FromSpawn p o s (resultPool (incoming s o launch) z child true) z (some 2) stop final ∧
    Second p f o (Post.continued z (some 2) final) next atSpawn ∧
    ∃ c xs ys, Raw.beginAt Raw.machine p 10 = some c ∧ Fuel.tape p o s header = some (c,xs) ∧
      let before := xs ++ Fuel.toLimit (some 2) ++ Fuel.suffix (some 2)
      let full := before ++ ys
      full.length = 106 ∧
      (Raw.run Raw.machine p root.budget c full).1 = .abort .steps ∧
      (∀ b : Raw.Budget, b.steps < 84 → b.depth = root.budget.depth →
        (Raw.run Raw.machine p b c full).1 = .abort .steps) ∧
      (∀ b : Raw.Budget, 84 ≤ b.steps → b.depth = root.budget.depth →
        Raw.run Raw.machine p b c full = (.running,atSpawn.ctrl)) ∧
      Raw.run Raw.source p budget (Raw.erase Raw.machine c) full =
        (.running,Raw.erase Raw.machine atSpawn.ctrl)

theorem twiceFromBytes (ok : inspect bs = some (p,s,next,atSpawn))
    (one : o 0 = true) (two : o 1 = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Both p s o next atSpawn := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,s,read,r,header,launch,z,child,base,_,count,stop,final,validated,f,fn,next,atSpawn,
    found,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨unique,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound read
  obtain ⟨_,input⟩ := checked.inspect
  rw [base] at input
  cases input
  obtain ⟨_,_,entry⟩ := checked.launchFn
  have scheduled := Accept.scheduled base entry one two
  obtain ⟨post,allowed⟩ := Fuel.scheduledAllowance scheduled count true validated
  have second := recovered (parent := Post.continued z (some 2) final) rfl post.separate found o
  obtain ⟨ys,len,run⟩ := second.actual
  obtain ⟨c,xs,start,record,total,cut,through⟩ := allowed.whole
  change Raw.run Raw.machine p budget final ys = _ at run
  let before := xs ++ Fuel.toLimit (some 2) ++ Fuel.suffix (some 2)
  have cost : before.length = 82 := total
  have result : Raw.run Raw.machine p budget c (before ++ ys) = (.running,atSpawn.ctrl) := by
    have first : Raw.run Raw.machine p budget c before = (.running,final) :=
      through budget (by decide) rfl
    rw [Raw.splice,first]
    exact run
  refine ⟨unique,header,launch,z,child,stop,final,f,scheduled,fn,checked.launchFn,found,post,second,c,xs,ys,start,record,?_⟩
  change (before ++ ys).length = 106 ∧ _
  refine ⟨by rw [List.length_append,cost,len],?_,fun b short depth => ?_,fun b room depth => ?_,?_⟩
  · change (Raw.run Raw.machine p root.budget c (before ++ ys)).1 = _
    change (Raw.run Raw.machine p root.budget c before).1 = _ at cut
    rw [Raw.splice]
    simp only [cut,Raw.continuing,Bool.false_eq_true,if_false]
  · have zero : c.ticks = 0 := by
      simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at start
      obtain ⟨_,_,_,_,rfl⟩ := start
      rfl
    exact Raw.insufficient (b := budget) zero depth result (second.ready.1.symm ▸ short)
  · exact Raw.continuedRun (b := budget) room depth.symm result
  · rw [← Raw.projects,Raw.finalView,result]

#print axioms twiceFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
