import HostProjectedRowsInput

/-! Require actual argument names, resource budgets and
    successful evaluation of every declared entry clause. Relate
    the result to the decoded program and the grant inventory. -/
namespace Makoto.S1.HostReserve.Projected.Rows
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env : Lengths.Origin}
def qualify (bytes : List UInt8) (a : Request obs) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat) := do
  let (p,root,code,r) ← verify bytes a.fid ids depth n
  guard (StaticVec.arguments p root a.args).isSome
  guard (test p root a.args)
  guard (r ≤ a.fuel ∧ r ≤ a.budget.steps ∧ r < a.budget.depth)
  return (p,root,code,r)

variable {bytes : List UInt8} {code : Block}

theorem admitted (ok : qualify bytes a ids depth n = some (p,root,code,r)) :
    verify bytes a.fid ids depth n = some (p,root,code,r) ∧
    (∃ s, StaticVec.arguments p root a.args = some s) ∧
    Enough a r ∧ ∀ [Goal.Meaning], Goal.Requires p root a.args := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Option.isSome_iff_exists] at ok
  obtain ⟨_,_,_,_,pass,_,prep,_,ok,_,enough,rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨pass,prep,enough,fun [_] => requires ok⟩

theorem accepted (ok : qualify bytes a ids depth n = some (p,root,code,r)) :
    ∃ s, Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some root ∧
    root.body = some code ∧ Calls.prepare p root a.args = some s ∧
    ∃ ans, entry bytes a = .success ans ∧
      ans.history.length ≤ r ∧ Static.Has p false root.ret ans.value ∧
      Full.Correct machine (engine obs a.oracle) p root a.budget
        (Flow.initialAt a code) (start a root s) ans ∧
      a.next ≤ ans.memory.next ∧ (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Nodup ∧
      ∃ issued, (start a root s).stock = issued ++ ans.memory.stock ∧
        BoxOracle.grants a.oracle ans.memory.next =
          BoxOracle.grants a.oracle a.next + issued.length ∧
        (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf root) 0 a.args ++ issued) := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨checked,⟨s,args⟩,enough,admits⟩ := admitted ok
  refine ⟨s,?_⟩
  obtain ⟨pass,ans,run,len,typed⟩ := succeeds checked args admits enough
  obtain ⟨read,fn,body,_⟩ := CallsFlow.verified pass
  have prep := (StaticVec.unpack args).1
  obtain ⟨p',f',t,h,read',fn',first,prep',correct,owners⟩ := fromBytes run
  rw [read] at read'
  cases read'
  rw [fn] at fn'
  cases fn'
  have initial : Raw.beginAt machine p a.fid = some (Flow.initialAt a code) := by
    simp [Raw.beginAt,fn,body,Flow.initialAt,Flow.cursor,Raw.start]
  rw [initial] at first
  rw [prep] at prep'
  cases first
  cases prep'
  exact ⟨read,fn,body,prep,ans,run,len,typed,correct,owners⟩

#print axioms admitted
#print axioms accepted
end Makoto.S1.HostReserve.Projected.Rows
