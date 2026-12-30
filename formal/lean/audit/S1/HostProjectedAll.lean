import HostProjectedLive

/-! One executable check on bytes, arguments and resources suffices
    for every allocation oracle. Issued names are exactly the consumed
    prefix of the fresh supply, including retired backing storage. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticBox HostBox
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {site fuel tick fid : Nat} {loc : Schema.Span} {x next : Window}
    {bytes : List UInt8} {code : Block}

def qualify (bytes : List UInt8) (a : Request obs) : Option (Schema.Program × Func × Nat) := do
  let (p,f) ← verify bytes a.fid
  let code ← f.body
  let store ← StaticVec.arguments p f a.args
  guard (0 < a.budget.depth ∧ code.length ≤ a.budget.steps ∧ code.length ≤ a.fuel)
  guard (guards p code (start a f store))
  return (p,f,code.length)

theorem finishes {n : Nat} (ok : qualify bytes a = some (p,f,n)) :
    ∃ ans, entry bytes a = .success ans ∧ ans.state.ticks = n ∧ ans.history.length = n ∧
      Static.Has p false f.ret ans.value := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,pass,code,bodyAt,s,args,_,⟨depth,steps,fuel⟩,_,tests,rfl,rfl,rfl⟩ := ok
  obtain ⟨xs,_,fn,decl,src,scanOk⟩ := verified pass
  obtain ⟨ys,other,over|run⟩ := complete pass args
  · exact False.elim (Nat.ne_of_gt depth over.1)
  rw [bodyAt] at src other
  cases src
  cases other
  generalize entry bytes a = r at run ⊢
  cases run with
  | done time history typed => exact ⟨_,rfl,by simpa using time,history,typed⟩
  | limit short => omega
  | bounds room path _ slot _ bad _ =>
    exact False.elim (guarded decl scanOk (init decl fn args) (machine.init _)
      (by simpa [HostBox.start,HostBox.initial] using room.1) room.2 tests path slot bad)

theorem all {n : Nat} (ok : qualify bytes a = some (p,f,n)) (oracle : Heap.Oracle) :
    Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some f ∧
    ∃ ans c store, entry bytes {a with oracle} = .success ans ∧
      Raw.beginAt machine p a.fid = some c ∧ Calls.prepare p f a.args = some store ∧
      ans.state.ticks = n ∧ ans.history.length = n ∧ Static.Has p false f.ret ans.value ∧
      Full.Correct machine (engine obs oracle) p f a.budget c (start a f store) ans ∧
      a.next ≤ ans.memory.next ∧ (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Nodup ∧
      ∃ issued, (start a f store).stock = issued ++ ans.memory.stock ∧
        BoxOracle.grants oracle ans.memory.next = BoxOracle.grants oracle a.next + issued.length ∧
        (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued) := by
  obtain ⟨ans,run,ticks,history,typed⟩ := finishes (a := {a with oracle}) ok
  obtain ⟨p',f',c,s,read,fn,first,prep,correct,owners⟩ := fromBytes run
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,pass,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ := ok
  obtain ⟨_,read',fn',_⟩ := verified pass
  rw [read'] at read
  cases read
  dsimp only at fn
  rw [fn'] at fn
  cases fn
  exact ⟨read',fn',ans,c,s,run,first,prep,ticks,history,typed,correct,owners⟩

#print axioms finishes
#print axioms all
end Makoto.S1.HostReserve.Projected
