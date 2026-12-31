import HostProjectedGoalDrive

/-! One obligation per emitted return and original ensures clause.
    Its hypothesis concerns logical values only. It does not assume a
    successful execution, a caller's postcondition or any allocation. -/
namespace Makoto.S1.HostReserve.Projected.Post
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {src env : Lengths.Origin}

structure Question where
  path : Path
  clause : Clause

def questions (f : Func) (paths : List Path) : List Question :=
  paths.flatMap fun path => f.ensures.map fun clause => ⟨path,clause⟩

def Related (f : Func) (j : Nat) (v : Goal.View) : Prop :=
  v.result = v.old j ∧ ∀ l, Goal.exclusive f l = false → v.cur l = v.old l

def AllGoals [Goal.Meaning] (p : Schema.Program) (f : Func) (paths : List Path) : Prop :=
  ∀ q ∈ questions f paths, ∀ view, Related f q.path.parameter view →
    (Goal.mean p view q.clause.prop).yes

theorem count (f : Func) (paths : List Path) :
    (questions f paths).length = paths.length * f.ensures.length := by
  induction paths with
  | nil => simp [questions]
  | cons x xs ih =>
    simp only [questions,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

variable {paths : List Path} {bytes : List UInt8} {code : Block} {path : Path}

theorem promises [Goal.Meaning] (all : AllGoals p f paths)
    (existsPath : path ∈ paths) (atResult : Goal.image v = Goal.inputs args path.parameter) :
    Goal.Promises p f args t v := by
  intro clause mem
  have inside : Question.mk path clause ∈ questions f paths :=
    List.mem_flatMap.mpr ⟨path,existsPath,List.mem_map.mpr ⟨clause,mem,rfl⟩⟩
  apply all _ inside
  exact ⟨atResult,fun l left => by simp only [Goal.finals,left,Bool.false_eq_true,if_false]⟩

def emit (bytes : List UInt8) (fid : Nat) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat × List Path) := do
  let (p,f,code,r) ← Lengths.verify bytes fid ids depth n
  let c ← Raw.beginAt machine p fid
  let paths ← generate p n c none (initial f)
  return (p,f,code,r,paths)

theorem emitted (made : emit bytes fid ids depth n = some (p,f,code,r,paths)) :
    Lengths.verify bytes fid ids depth n = some (p,f,code,r) ∧
    ∃ c, Raw.beginAt machine p fid = some c ∧
      price p n c none = some r ∧ generate p n c none (initial f) = some paths := by
  simp only [emit,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,verify,c,atEntry,_,scan,rfl,rfl,rfl,rfl,rfl⟩ := made
  refine ⟨verify,c,atEntry,?_,scan⟩
  simp only [Lengths.verify,Controls.measure,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at verify
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,_,_,_,_,entry,_,cost,rfl,rfl,rfl,rfl⟩,
    _,_,_,_,rfl,rfl,rfl,rfl⟩ := verify
  cases entry.symm.trans atEntry
  exact cost

#print axioms count
#print axioms promises
#print axioms emitted
end Makoto.S1.HostReserve.Projected.Post
