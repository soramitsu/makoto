import HostProjectedFlowPrefix

/-! Bind the invariant to decoded Core and the real input owner checks.
    The checker depth constrains syntax, independently of the runtime
    fuel, tick budget and actual number of loop visits. -/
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

variable {bytes : List UInt8} {s : Store} {ticks : Nat} {why : Full.Fault}

def verify (bytes : List UInt8) (a : Request obs) (depth : Nat) :
    Option (Schema.Program × Func × Store × Block) := do
  let p ← Raw.decodeAll bytes
  let f ← p.fns[a.fid]?
  let code ← f.body
  guard (Calls.declared p f)
  let .none ← check p f depth (Static.begin f) code | none
  let s ← StaticVec.arguments p f a.args
  return (p,f,s,code)

def initialAt (a : Request obs) (code : Block) :=
  cursor a.fid 0 [.block (machine.start code)]

theorem verified (ok : verify bytes a depth = some (p,f,s,code)) :
    Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some f ∧
    Calls.declared p f = true ∧ f.body = some code ∧
    Calls.prepare p f a.args = some s ∧ Ready p f a (initialAt a code) (start a f s) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,read,_,fn,_,body,_,decl,_,scan,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨_,args,rfl,rfl,rfl,rfl⟩ := rest
  exact ⟨read,fn,decl,body,(StaticVec.unpack args).1,
    _,_,_,rfl,init decl fn args,initial (checked scan)⟩

theorem started (ok : verify bytes a depth = some (p,f,s,code))
    (room : 0 < a.budget.depth) :
    entry bytes a = drive machine (engine obs a.oracle) p f a.budget a.fuel
      (initialAt a code) (start a f s) := by
  obtain ⟨read,fn,_,body,args,_⟩ := verified ok
  have first : Raw.beginAt machine p a.fid = some (initialAt a code) := by
    simp [Raw.beginAt,fn,body,initialAt,cursor,Raw.start]
  simp only [entry,read,Projected.enter,Nat.ne_of_gt room,if_false,fn,first,args]

theorem refusals (ok : verify bytes a depth = some (p,f,s,code))
    (bad : entry bytes a = .rejected why site ticks) :
    (a.budget.depth = 0 ∧ why = .limit ∧ site = 0 ∧ ticks = 0) ∨
    ∃ n t z, n ≤ a.fuel ∧ Live machine (engine obs a.oracle) p f a.budget n
        (initialAt a code) (start a f s) t z ∧ Ready p f a t z ∧
      Stops machine (engine obs a.oracle) p f a.budget (a.fuel-n) t z why site ticks ∧
      Reason a (a.fuel-n) t z why := by
  obtain ⟨read,_,decl,_,_,ready⟩ := verified ok
  by_cases low : a.budget.depth = 0
  · simp only [entry,read,Projected.enter,low,if_true,Full.Outcome.rejected.injEq] at bad
    exact .inl ⟨low,bad.1.symm,bad.2.1.symm,bad.2.2.symm⟩
  rw [started ok (by omega)] at bad
  exact .inr (failure decl ready (by simp [HostBox.start,HostBox.initial]) bad)

#print axioms verified
#print axioms started
#print axioms refusals
end Makoto.S1.HostReserve.Projected.Flow
