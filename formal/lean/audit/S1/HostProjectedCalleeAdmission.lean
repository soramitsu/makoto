import HostProjectedCalleeTable

/-! Evaluate the original row clauses, including all intermediate
    dynamic selectors, and require the measured resources. The chosen
    oracle can still be replaced after the admission decision. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

open Cooperative.Network.Typed.Clock
variable {bytes : List UInt8} {syntaxDepth : Nat} {paths : List Post.Path}

def qualify (bytes : List UInt8) (a : Request obs) (depth n syntaxDepth : Nat) :
    Option (Schema.Program × Func × Nat × List Post.Path) := do
  let p ← verify bytes depth n syntaxDepth
  let (f,r,paths) ← packet bytes p depth n syntaxDepth a.fid
  guard (StaticVec.arguments p f a.args).isSome
  guard (Rows.test p f a.args)
  guard (r ≤ a.fuel ∧ r ≤ a.budget.steps ∧ r < a.budget.depth)
  return (p,f,r,paths)

theorem admitted (ok : qualify bytes a depth n syntaxDepth = some (p,f,r,paths))
    (o : Heap.Oracle) :
    verify bytes depth n syntaxDepth = some p ∧
    (∀ [Goal.Meaning], Post.AllGoals p f paths ∧ Goal.Requires p f a.args) ∧
    ∃ out, entry bytes {a with oracle := o} = .success out ∧ out.history.length ≤ r ∧
      Static.Has p false f.ret out.value ∧
      Projection.Scheduled bytes p {a with oracle := o} f out ∧
      ∀ [Goal.Meaning], Goal.Promises p f a.args out.memory.host.calls.live.store out.value := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Option.isSome_iff_exists] at ok
  obtain ⟨_,table,_,_,_,hit,_,prep,_,pre,_,enough,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨_,_,all⟩ := certified (package table).1 hit
  refine ⟨table,fun [_] => ⟨all.1,Rows.requires pre⟩,?_⟩
  let run := fun (m : Goal.Meaning) =>
    letI := m
    (@all m).2 {a with oracle := o} rfl prep (Rows.requires pre) enough
  obtain ⟨out,done,cost,typed,_,scheduled⟩ := run ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine ⟨out,done,cost,typed,scheduled,?_⟩
  intro m
  obtain ⟨w,other,_,_,post,_⟩ := run m
  cases done.symm.trans other
  exact post

#print axioms admitted
end Makoto.S1.HostReserve.Projected.Callee
