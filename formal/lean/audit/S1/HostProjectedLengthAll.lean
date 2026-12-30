import HostProjectedLengthTotal

/-! Pair literal and relative bounds at each site. A single
    traversal covers every named input satisfying the entry declaration,
    including all row lengths allowed by the decoded argument types. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

variable {bytes : List UInt8} {code : Block}

def verify (bytes : List UInt8) (fid : Nat) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat) := do
  let (p,root,code,r) ← measure bytes fid ids depth n
  let c ← Raw.beginAt machine p fid
  guard (paired.scan p n c none (Ranges.initial root,guards root))
  return (p,root,code,r)

variable [Goal.Meaning]

theorem succeeds (ok : verify bytes a.fid ids depth n = some (p,root,code,r))
    (args : StaticVec.arguments p root a.args = some s) (admits : Goal.Requires p root a.args)
    (enough : Enough a r) :
    CallsFlow.verify bytes a ids depth = some (p,root,s,code) ∧
    ∃ ans, entry bytes a = .success ans ∧ ans.history.length ≤ r ∧
      Static.Has p false root.ret ans.value := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,pass,_,first,_,safe,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨verified,atEntry,cost⟩ := measured pass args
  rw [atEntry] at first
  cases first
  have table := (CallsFlow.verified verified).2.2.2.2.1
  have deep : 0 < a.budget.depth := Nat.lt_of_le_of_lt (Nat.zero_le _) enough.2.2
  obtain ⟨ready,drive⟩ := CallsFlow.opened verified deep
  rw [drive]
  refine ⟨verified,paired.totalRun table ready (by simp [HostBox.start,HostBox.initial])
    cost safe ⟨Ranges.entryValid (StaticVec.unpack args).1 admits,
      entryValid (StaticVec.unpack args).1 admits⟩ ⟨enough.1,?_,?_⟩ (fun _ eq => nomatch eq)⟩
  · simpa [Flow.initialAt,Flow.cursor] using enough.2.1
  · simpa [Flow.initialAt,Flow.cursor] using enough.2.2

theorem all (ok : verify bytes a.fid ids depth n = some (p,root,code,r))
    (args : StaticVec.arguments p root a.args = some s) (admits : Goal.Requires p root a.args)
    (enough : Enough a r) :
    Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some root ∧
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
  obtain ⟨pass,ans,run,len,typed⟩ := succeeds ok args admits enough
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

#print axioms succeeds
#print axioms all
end Makoto.S1.HostReserve.Projected.Lengths
