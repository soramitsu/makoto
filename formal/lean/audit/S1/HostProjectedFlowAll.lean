import HostProjectedFlowTotal

/-! A single finite check yields termination, static return typing,
    faithful raw execution and exact ownership for every oracle. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

variable {bytes : List UInt8} {s : Store}

def qualify (bytes : List UInt8) (a : Request obs) (depth : Nat) :
    Option (Schema.Program × Func × Store × Block) := do
  let (p,f,s,code) ← verify bytes a depth
  guard (0 < a.budget.depth)
  guard (cover obs p f a.budget a.fuel (initialAt a code) (start a f s))
  return (p,f,s,code)

theorem finishes (ok : qualify bytes a depth = some (p,f,s,code)) :
    verify bytes a depth = some (p,f,s,code) ∧
    ∃ ans, entry bytes a = .success ans ∧ ans.history.length ≤ a.fuel ∧
      Static.Has p false f.ret ans.value := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,pass,_,room,_,search,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨_,_,decl,_,_,ready⟩ := verified pass
  rw [started pass room]
  exact ⟨pass,total decl ready (by simp [HostBox.start,HostBox.initial]) search⟩

theorem all (ok : qualify bytes a depth = some (p,f,s,code)) (oracle : Heap.Oracle) :
    Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some f ∧
    f.body = some code ∧ Calls.prepare p f a.args = some s ∧
    ∃ ans, entry bytes {a with oracle} = .success ans ∧
      ans.history.length ≤ a.fuel ∧ Static.Has p false f.ret ans.value ∧
      Full.Correct machine (engine obs oracle) p f a.budget
        (initialAt a code) (start a f s) ans ∧
      a.next ≤ ans.memory.next ∧ (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Nodup ∧
      ∃ issued, (start a f s).stock = issued ++ ans.memory.stock ∧
        BoxOracle.grants oracle ans.memory.next = BoxOracle.grants oracle a.next + issued.length ∧
        (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued) := by
  obtain ⟨pass,ans,run,len,typed⟩ := finishes (a := {a with oracle}) ok
  obtain ⟨read,fn,_,body,prep,_⟩ := verified (a := a) pass
  obtain ⟨p',f',t,h,read',fn',first,prep',correct,owners⟩ := fromBytes run
  rw [read] at read'
  cases read'
  dsimp only at fn' first prep'
  rw [fn] at fn'
  cases fn'
  have initial : Raw.beginAt machine p a.fid = some (initialAt a code) := by
    simp [Raw.beginAt,fn,body,initialAt,cursor,Raw.start]
  rw [initial] at first
  rw [prep] at prep'
  cases first
  cases prep'
  exact ⟨read,fn,body,prep,ans,run,len,typed,correct,owners⟩

#print axioms finishes
#print axioms all
end Makoto.S1.HostReserve.Projected.Flow
