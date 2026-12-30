import HostProjectedRankTotal

/-! The package checker sees no input memory, heap oracle or runtime
    budget. The price is a bound on history length and a sufficient
    tick budget. One extra level of stack capacity always suffices. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
variable {bytes : List UInt8} {code : Block} {ticks siteId : Nat}

def measure (bytes : List UInt8) (fid : Nat) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat) := do
  let p ← Raw.decodeAll bytes
  guard (fid ∈ ids ∧ CallsFlow.closed p ids depth = true)
  let root ← p.fns[fid]?
  let code ← root.body
  let c ← Raw.beginAt machine p fid
  let r ← price p n c none
  return (p,root,code,r)

def check (bytes : List UInt8) (fid : Nat) (ids : List Nat) (depth n : Nat) :
    Option (Schema.Program × Func × Block × Nat) := do
  let (p,root,code,r) ← measure bytes fid ids depth n
  let c ← Raw.beginAt machine p fid
  guard (bounded p n c none)
  return (p,root,code,r)

def Enough (a : Request obs) (r : Nat) :=
  r ≤ a.fuel ∧ r ≤ a.budget.steps ∧ r < a.budget.depth

theorem measured (ok : measure bytes a.fid ids depth n = some (p,root,code,r))
    (args : StaticVec.arguments p root a.args = some s) :
    CallsFlow.verify bytes a ids depth = some (p,root,s,code) ∧
    Raw.beginAt machine p a.fid = some (Flow.initialAt a code) ∧
    price p n (Flow.initialAt a code) none = some r := by
  simp only [measure,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨program,read,_,table,_,fn,source,body,_,first,_,cost,rfl,rfl,rfl,rfl⟩ := ok
  have atEntry : Raw.beginAt machine program a.fid = some (Flow.initialAt a source) := by
    simp [Raw.beginAt,fn,body,Flow.initialAt,Flow.cursor,Raw.start]
  rw [atEntry] at first
  cases first
  refine ⟨?_,atEntry,cost⟩
  simp [CallsFlow.verify,read,table.1,table.2,fn,body,args,guard]

theorem notExhausted (ok : measure bytes a.fid ids depth n = some (p,root,code,r))
    (args : StaticVec.arguments p root a.args = some s)
    (enough : Enough a r) :
    entry bytes a ≠ .rejected .limit siteId ticks := by
  obtain ⟨pass,_,cost⟩ := measured ok args
  exact noLimits pass cost ⟨enough.1,by simpa [Flow.initialAt,Flow.cursor] using enough.2.1,
    by simpa [Flow.initialAt,Flow.cursor] using enough.2.2⟩

#print axioms measured
#print axioms notExhausted
end Makoto.S1.HostReserve.Projected.Controls
