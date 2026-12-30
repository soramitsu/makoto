import HostProjectedCallsPrefix

/-! Verify the root, its prepared arguments and the complete declared
    table before running the existing projected allocation engine. -/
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

def verify (bytes : List UInt8) (a : Request obs) (ids : List Nat) (depth : Nat) :
    Option (Schema.Program × Func × Store × Block) := do
  let p ← Raw.decodeAll bytes
  guard (a.fid ∈ ids ∧ closed p ids depth = true)
  let root ← p.fns[a.fid]?
  let code ← root.body
  let s ← StaticVec.arguments p root a.args
  return (p,root,s,code)

theorem verified (ok : verify bytes a ids depth = some (p,root,s,code)) :
    Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some root ∧
    root.body = some code ∧ StaticVec.arguments p root a.args = some s ∧
    Family p ids ∧ Calls.declared p root = true ∧
    Code p ids root (Static.begin root) code none := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,⟨mem,checked⟩,_,fn,_,body,_,args,rfl,rfl,rfl,rfl⟩ := ok
  have table := family checked
  obtain ⟨decl,_,hit,pass⟩ := table _ mem _ fn
  rw [body] at hit
  cases hit
  exact ⟨read,fn,body,args,table,decl,pass⟩

theorem opened (ok : verify bytes a ids depth = some (p,root,s,code))
    (room : 0 < a.budget.depth) :
    Ready p ids root a (Flow.initialAt a code) (start a root s) ∧
    entry bytes a = drive machine (engine obs a.oracle) p root a.budget a.fuel
      (Flow.initialAt a code) (start a root s) := by
  obtain ⟨read,fn,body,args,_,decl,pass⟩ := verified ok
  have first : Raw.beginAt machine p a.fid = some (Flow.initialAt a code) := by
    simp [Raw.beginAt,fn,body,Flow.initialAt,Flow.cursor,Raw.start]
  have ctx := init decl fn args
  refine ⟨⟨_,Calls.sizes a.args,_,_,_,_,_,rfl,
    ⟨decl,ctx.standing,rfl,ctx.frame,ctx.sized,ctx.names,?_,.home⟩,initial pass⟩,?_⟩
  · change a.budget.depth - 1 + 0 + 1 = a.budget.depth
    omega
  simp only [entry,read,Projected.enter,Nat.ne_of_gt room,if_false,fn,first,(StaticVec.unpack args).1]

theorem refusals (ok : verify bytes a ids depth = some (p,root,s,code))
    (bad : entry bytes a = .rejected why site ticks) :
    (a.budget.depth = 0 ∧ why = .limit ∧ site = 0 ∧ ticks = 0) ∨
    ∃ n t z, n ≤ a.fuel ∧ Live machine (engine obs a.oracle) p root a.budget n
        (Flow.initialAt a code) (start a root s) t z ∧ Ready p ids root a t z ∧
      Stops machine (engine obs a.oracle) p root a.budget (a.fuel-n) t z why site ticks ∧
      Reason a (a.fuel-n) t z why := by
  obtain ⟨read,_,_,_,table,_⟩ := verified ok
  by_cases low : a.budget.depth = 0
  · simp only [entry,read,Projected.enter,low,if_true,Full.Outcome.rejected.injEq] at bad
    exact .inl ⟨low,bad.1.symm,bad.2.1.symm,bad.2.2.symm⟩
  obtain ⟨ready,eq⟩ := opened ok (by omega)
  rw [eq] at bad
  exact .inr (failure table ready (by simp [HostBox.start,HostBox.initial]) bad)

#print axioms verified
#print axioms opened
#print axioms refusals
end Makoto.S1.HostReserve.Projected.CallsFlow
