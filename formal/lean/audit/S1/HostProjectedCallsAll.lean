import HostProjectedCallsTotal

/-! Checking the caller, call table and input memory once gives
    the same return and ownership guarantees for every allocation policy.
    The grants and return values themselves may differ by policy. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}
variable {bytes : List UInt8} {s : Store} {ticks : Nat} {why : Full.Fault}

theorem all (ok : qualify bytes a ids depth = some (p,root,s,code)) (oracle : Heap.Oracle) :
    Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some root ∧
    root.body = some code ∧ Calls.prepare p root a.args = some s ∧
    ∃ ans, entry bytes {a with oracle} = .success ans ∧
      ans.history.length ≤ a.fuel ∧ Static.Has p false root.ret ans.value ∧
      Full.Correct machine (engine obs oracle) p root a.budget
        (Flow.initialAt a code) (start a root s) ans ∧
      a.next ≤ ans.memory.next ∧ (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Nodup ∧
      ∃ issued, (start a root s).stock = issued ++ ans.memory.stock ∧
        BoxOracle.grants oracle ans.memory.next = BoxOracle.grants oracle a.next + issued.length ∧
        (ans.value.owners ++ Calls.engine.books ans.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf root) 0 a.args ++ issued) := by
  obtain ⟨pass,ans,run,len,typed⟩ := finishes (a := {a with oracle}) ok
  obtain ⟨read,fn,body,args,_⟩ := verified (a := a) pass
  have prep := (StaticVec.unpack args).1
  obtain ⟨p',f',t,h,read',fn',first,prep',correct,owners⟩ := fromBytes run
  rw [read] at read'
  cases read'
  dsimp only at fn' first prep'
  rw [fn] at fn'
  cases fn'
  have initial : Raw.beginAt machine p a.fid = some (Flow.initialAt a code) := by
    simp [Raw.beginAt,fn,body,Flow.initialAt,Flow.cursor,Raw.start]
  rw [initial] at first
  rw [prep] at prep'
  cases first
  cases prep'
  exact ⟨read,fn,body,prep,ans,run,len,typed,correct,owners⟩

#print axioms all
end Makoto.S1.HostReserve.Projected.CallsFlow
