import HostProjectedRowsTracker

/-! Decode the original program and discharge every selected
    bounds test. The guarantee quantifies over named inputs satisfying
    the entry conditions and over every allocator stream. -/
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
variable {bytes : List UInt8} {code : Block}

def verify (bytes : List UInt8) (fid : Nat) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat) := do
  let (p,root,code,r) ← measure bytes fid ids depth n
  let c ← Raw.beginAt machine p fid
  guard ((triple root).scan p n c none (startFacts root))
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
  obtain ⟨_,root,_,_,pass,_,first,_,safe,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨verified,atEntry,cost⟩ := measured pass args
  rw [atEntry] at first
  cases first
  have table := (CallsFlow.verified verified).2.2.2.2.1
  have deep : 0 < a.budget.depth := Nat.lt_of_le_of_lt (Nat.zero_le _) enough.2.2
  obtain ⟨ready,drive⟩ := CallsFlow.opened verified deep
  rw [drive]
  refine ⟨verified,(triple root).totalRun table ready (by simp [HostBox.start,HostBox.initial])
    cost safe (started (a := a) args admits) ⟨enough.1,?_,?_⟩ (fun _ eq => nomatch eq)⟩
  · simpa [Flow.initialAt,Flow.cursor] using enough.2.1
  · simpa [Flow.initialAt,Flow.cursor] using enough.2.2

#print axioms succeeds
end Makoto.S1.HostReserve.Projected.Rows
