import HostProjectedBody

/-! From canonical Core and prepared arguments, cover every budget and
    allocation stream. A caller proving the actual index inequalities
    gets totality with the ordinary cost of the block. -/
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

theorem complete (ok : verify bytes a.fid = some (p,f))
    (args : StaticVec.arguments p f a.args = some s) :
    ∃ code, f.body = some code ∧
      ((a.budget.depth = 0 ∧ entry bytes a = .rejected .limit 0 0) ∨
       Complete p f a code (machine.start code) (start a f s) a.fuel 0 (entry bytes a)) := by
  obtain ⟨code,read,fn,decl,bodyAt,checked⟩ := verified ok
  refine ⟨code,bodyAt,?_⟩
  by_cases depth : a.budget.depth = 0
  · exact .inl ⟨depth,by simp [entry,read,enter,depth]⟩
  have first : Raw.beginAt machine p a.fid = some (Across.point a.fid (machine.start code) [] [] 0) := by
    simp [Raw.beginAt,fn,bodyAt,Across.point,Raw.start]
  right
  simp only [entry,read,enter,depth,if_false,fn,first,(StaticVec.unpack args).1]
  exact body decl checked (init decl fn args) (machine.init code)
    (by simp [HostBox.start,HostBox.initial]) 0

def Indices (p : Schema.Program) (f : Func) (a : Request obs) (s : Store)
    (code : Block) : Prop :=
  ∀ {n w next z dst o q site loc i t row},
    Live machine (engine obs a.oracle) p f a.budget n
      (Across.point a.fid (machine.start code) [] [] 0) (start a f s)
      (Across.point a.fid w [] [] (0+n)) z →
    machine.fetch w = some (⟨.BoundsCheck dst o q,site,loc⟩,next) →
    readOperand z.host.calls.live.store o = some (number i .Usize,t) →
    rowAt t q = some row → 0 ≤ i ∧ i < (row.hi-row.lo : Nat)

theorem total (ok : verify bytes a.fid = some (p,f))
    (args : StaticVec.arguments p f a.args = some s)
    (src : f.body = some code) (depth : 0 < a.budget.depth)
    (steps : code.length ≤ a.budget.steps) (fuel : code.length ≤ a.fuel)
    (safe : Indices p f a s code) :
    ∃ ans, entry bytes a = .success ans ∧ ans.state.ticks = code.length ∧
      ans.history.length = code.length ∧ Static.Has p false f.ret ans.value := by
  obtain ⟨xs,bodyAt,over|run⟩ := complete ok args
  · exact False.elim (Nat.ne_of_gt depth over.1)
  rw [src] at bodyAt
  cases bodyAt
  generalize entry bytes a = r at run ⊢
  cases run with
  | done time history typed => exact ⟨_,rfl,by simpa using time,history,typed⟩
  | limit short => omega
  | bounds _ path _ _ found bad _ =>
    obtain ⟨_,_,_,rfl,_,_,_,read,row,wrong⟩ := bad
    exact False.elim (wrong (safe path found read row))

#print axioms complete
#print axioms total
end Makoto.S1.HostReserve.Projected
