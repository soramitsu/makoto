import HostProjectedGoalTable

/-! An admitted caller needs no external semantics or store proof.
    The same decision covers every allocation oracle, and every
    interpretation satisfies the postconditions for the same output. -/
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

open Cooperative.Network.Typed.Clock
variable {bytes : List UInt8} {code : Block} {paths : List Path} {syntaxDepth : Nat}

def qualify (bytes : List UInt8) (a : Request obs) (depth n syntaxDepth : Nat) :
    Option (Schema.Program × Func × Block × Nat × List Path) := do
  let p ← verify bytes depth n syntaxDepth
  let (q,f,code,r,paths) ← emit bytes a.fid (bodies p) depth n
  guard (StaticVec.arguments q f a.args).isSome
  guard (Lengths.acceptsInputs q f a.args)
  guard (r ≤ a.fuel ∧ r ≤ a.budget.steps ∧ r < a.budget.depth)
  return (q,f,code,r,paths)

theorem admitted (ok : qualify bytes a depth n syntaxDepth = some (p,f,code,r,paths))
    (o : Heap.Oracle) :
    (∀ [Goal.Meaning], AllGoals p f paths ∧ Goal.Requires p f a.args) ∧
    ∃ out, entry bytes {a with oracle := o} = .success out ∧ out.history.length ≤ r ∧
      Static.Has p false f.ret out.value ∧
      Projection.Scheduled bytes p {a with oracle := o} f out ∧
      ∀ [Goal.Meaning], Goal.Promises p f a.args out.memory.host.calls.live.store out.value := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Option.isSome_iff_exists] at ok
  obtain ⟨q,check,_,_,_,_,_,made,_,prep,_,pre,_,enough,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨same,_,done⟩ := package check
  obtain ⟨read,idx,body⟩ := original made
  cases (same _).mp (Raw.represents read)
  obtain ⟨_,_,valid,all⟩ := done _ _ _ idx body
  cases valid.symm.trans made
  refine ⟨fun [_] => ⟨all.1,Lengths.requires pre⟩,?_⟩
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨out,run,cost,typed,_,played⟩ :=
    all.2 {a with oracle := o} rfl prep (Lengths.requires pre) enough
  refine ⟨out,run,cost,typed,played,?_⟩
  intro meaning
  obtain ⟨w,other,_,_,post,_⟩ :=
    (@all meaning).2 {a with oracle := o} rfl prep (Lengths.requires pre) enough
  cases run.symm.trans other
  exact post

#print axioms admitted
end Makoto.S1.HostReserve.Projected.Post
