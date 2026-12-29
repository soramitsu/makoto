import HostCellDeclineSchedule

/-! From the actual bytes, classify the first declined fork under
    both setup grants. The 86 control transitions all run under one
    budget selected before the first parent instruction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192

def check (bs : List UInt8) : Option (Schema.Program × Chain × Start × Start) := do
  let p ← EchoLock.decode bs
  let (s,_,_,z,_) ← Accept.inspect p
  let _ ← EchoParent.Launch.inspect p
  guard (Fuel.counted p)
  let (_,final) ← Post.validate p z none
  let f ← p.fns[10]?
  let q ← prepare p f (Post.continued z none final)
  let t ← finish p f (resumed p q 0)
  return (p,s,q,t)

def Exact (p : Schema.Program) (s : Chain) (o : Heap.Oracle) (header t : Start) : Prop :=
  ∃ c xs ys, Raw.beginAt Raw.machine p 10 = some c ∧ Fuel.tape p o s header = some (c,xs) ∧
    let tape := xs ++ Fuel.toLimit none ++ Fuel.suffix none ++ ys
    tape.length = 86 ∧
    (Raw.run Raw.machine p root.budget c tape).1 = .abort .steps ∧
    (∀ b : Raw.Budget, b.steps < 70 → b.depth = root.budget.depth →
      (Raw.run Raw.machine p b c tape).1 = .abort .steps) ∧
    (∀ b : Raw.Budget, 70 ≤ b.steps → b.depth = root.budget.depth →
      Raw.run Raw.machine p b c tape = (.running,t.ctrl)) ∧
    Raw.run Raw.source p budget (Raw.erase Raw.machine c) tape =
      (.running,Raw.erase Raw.machine t.ctrl)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {f : Func}
    {bs : List UInt8} {header q t z : Start} {stop final : Post.Config}

theorem exactBudget (allowed : Fuel.Allowance p o s header z none stop final)
    (pending : Pending p f o (Post.continued z none final) q)
    (done : Returned p f o q t 0) : Exact p s o header t := by
  obtain ⟨ys,len,run⟩ := suffix pending done
  obtain ⟨c,xs,start,record,total,_,through⟩ := allowed.whole
  change Raw.run Raw.machine p budget final ys = _ at run
  let before := xs ++ Fuel.toLimit none ++ Fuel.suffix none
  have cost : before.length = 79 := total
  have result : Raw.run Raw.machine p budget c (before ++ ys) = (.running,t.ctrl) := by
    have first : Raw.run Raw.machine p budget c before = (.running,final) :=
      through budget (by decide) rfl
    rw [Raw.splice,first]
    exact run
  have zero : c.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at start
    obtain ⟨_,_,_,_,rfl⟩ := start
    rfl
  have short (b : Raw.Budget) (low : b.steps < 70) (depth : b.depth = root.budget.depth) :
      (Raw.run Raw.machine p b c (before ++ ys)).1 = .abort .steps :=
    Raw.insufficient (b := budget) zero depth result (done.position.1.symm ▸ low)
  refine ⟨c,xs,ys,start,record,?_,short _ (by decide) rfl,short,
    fun b room depth => Raw.continuedRun (b := budget) room depth.symm result,?_⟩
  · change (before ++ ys).length = 86
    rw [List.length_append,cost,len]
  · rw [← Raw.projects,Raw.finalView,result]

theorem fromBytes (ok : check bs = some (p,s,q,t)) (one : o 0 = true) (two : o 1 = true) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ header launch z child stop final f, Scheduled p o s header launch z child ∧
      p.fns[10]? = some f ∧
      Post.FromSpawn p o s (resultPool (incoming s o launch) z child false) z none stop final ∧
      Pending p f o (Post.continued z none final) q ∧ Returned p f o q t 0 ∧
      Refused p o s (resultPool (incoming s o launch) z child false) z q t stop ∧
      Exact p s o header t := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,read,s,header,launch,z,child,base,caller,out,entry,_,count,stop,final,validated,
    f,fn,q,run,t,finish,rfl,rfl,rfl,rfl⟩ := ok
  rw [EchoLock.decodeExact] at read
  have h := Accept.scheduled base entry one two
  obtain ⟨post,allowed⟩ := Fuel.scheduledAllowance h count false validated
  have pending := prepared (z := z) post.path fn post.separate run o
  have done := returned pending finish
  exact ⟨Raw.uniqueAt read,header,launch,z,child,stop,final,f,h,fn,post,pending,done,
    scheduled h post fn run finish,exactBudget allowed pending done⟩

#print axioms exactBudget
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
