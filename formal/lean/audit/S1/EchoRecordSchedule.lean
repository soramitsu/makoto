import EchoRecordSafe
import EchoLockReplay

/-! The actual lock site, checked caller captures and a valid mutex
    suffice to derive publication and unlock. No firing or preservation
    assumption is needed. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g : Func} {fp gp : Spans}
  {stmt : Stmt} {next cur : Raw.Window} {u : EchoLock.Frame} {q : Request}
  {c : Cursor} {stack : Raw.Spine Raw.Window} {b : Raw.Budget} {n : Nat}
  {pool : Pool} {old : V}

theorem permitted {op : Makoto.S1.Op EchoLock.Frame} {d : Stacks.Driver EchoLock.Frame V}
    (h : Shape p f g fp gp) (ok : capture p stmt u = some q)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (fuel : 26 ≤ n)
    (spec : ∀ x, d.cell 2 x ↔ StatsRefinement.Valid p 2 x) (resume : op.run u (.ok u))
    (model : Model) : Stacks.allowed model d op u (action p b n stmt u) :=
  allowed ok (maintains h ok depth steps fuel)
    (fun x => (spec x).trans (invariant h.stats x).symm) resume

def Completes (p : Schema.Program) (stmt : Stmt) (cur next : Raw.Window) : Prop :=
  ∀ {u : EchoLock.Frame} {q : Request} {pool : Pool} {old : V} {b : Raw.Budget} {n : Nat}
    {c : Cursor} {stack : Raw.Spine Raw.Window}, c.live.stack = .block cur :: stack →
    capture p stmt u = some q → pool.cells.read q.id = some ⟨.mutex,2,old⟩ →
    StatsRefinement.Valid p 2 old → 2 ≤ b.depth → 26 ≤ b.steps → 26 ≤ n →
    ∀ (m : Machine) (model : Model) (i t : Nat) (k : EchoLock.K),
    let up := EchoLock.suspended c next stack
    let total := Context.budget up b
    ∃ new o code, StatsRefinement.Valid p 2 new ∧
      Evidence p b n q old new Raw.Full.unit o ∧
      (∀ outcome, Tasks.Fire m pool i t (request model p b n stmt u k) outcome ↔
        outcome = .running (publish pool i t u k q.id new)) ∧
      Raw.step Raw.machine p total {} c = ⟨.call,.running,child up code⟩ ∧
      Context.Unlock Raw.machine p total (child up code) (Context.resume up o.state.ticks) o.choices

theorem completes (h : Shape p f g fp gp)
    (atSite : Raw.machine.fetch cur = some (stmt,next)) : Completes p stmt cur next := by
  intro u q pool old b n c stack top ok cell valid depth steps fuel m model i t k
  obtain ⟨x,y,got,put,hx,hy⟩ := numbers ok
  obtain ⟨r,s,rfl,hr,hs,_⟩ := (StatsRefinement.valid_iff h.stats).mp valid
  obtain ⟨ran,new⟩ := changes h got put hr hs hx hy depth steps fuel
  let after := publish pool i t u k q.id (recValue r s x y)
  have iff : ∀ outcome, Tasks.Fire m pool i t (request model p b n stmt u k) outcome ↔
      outcome = .running after := by
    intro outcome
    rw [fire ok cell]
    change (_ = commit _ _ _ _ _ _ (run p b n q (stats r s))) ↔ _
    rw [ran]
    rfl
  have fired := (iff (.running after)).mpr rfl
  obtain ⟨v,z,o,code,_,_,e,call,unlock⟩ :=
    synchronized top atSite ok cell ((invariant h.stats _).mpr valid) fired
  have same : run p b n q (stats r s) = .ok (v,z) := by
    unfold run
    have exec : Calls.enter p 13 (arguments q (stats r s)) b n = .success o := e.execution
    simp only [exec,e.exclusive,e.result]
  rw [ran] at same
  cases same
  exact ⟨_,o,code,new,e,iff,call,unlock⟩

def verifyLock (bs : List UInt8) : Bool :=
  (EchoLock.decode bs).any fun p => recognized p && program p &&
    (locate p).any fun (stmt,_) => site stmt

theorem lockFromBytes {bs : List UInt8} (yes : verifyLock bs = true) :
    ∃ p cur stmt next, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      EchoLock.window p = some cur ∧ locate p = some (stmt,next) ∧ program p = true ∧
      stmt = ⟨kind,47,stmt.span⟩ ∧ Completes p stmt cur next := by
  simp only [verifyLock,decodeExact,Option.any_eq_true,Bool.and_eq_true,Prod.exists] at yes
  obtain ⟨p,read,⟨ok,prog⟩,stmt,next,found,where'⟩ := yes
  obtain ⟨f,g,fp,gp,h⟩ := structural ok
  obtain ⟨cur,actual,fetch⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨p,cur,stmt,next,Raw.uniqueAt read,actual,found,prog,siteExact where',completes h fetch⟩

end Makoto.S1.EchoLock.Record
