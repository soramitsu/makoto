import HostTaskLevelStep
import RawRun

/-! Both arbitrary primitive replies and the actual host interpreter
    preserve the source invariant. Every edge read at an attained
    cursor belongs to the declaration currently running there. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {s z : Raw.Config Window} {a : Advice} {v : Raw.Frame Window}
    {k out : Spine Window} {c : Cont Window} {root : Raw.Block} {l : Raw.Loop}

variable {w next : Window} {st : Stmt} {tape : List Advice}

theorem Sourced.run (src : Sourced p s) :
    Sourced p (Raw.run Raw.machine p b s tape).2 := by
  induction tape generalizing s with
  | nil => exact src
  | cons hd tail ih =>
    rw [Raw.run]
    split
    · exact ih src.step
    exact src.step

theorem Sourced.live {S V E : Type} {m : Raw.Full.Engine S V E} {u t : S}
    (src : Sourced p s) (path : Live Raw.machine m p f b n s u z t) : Sourced p z := by
  induction path with
  | here => exact src
  | more _ _ ih => exact ih src.step

theorem Sourced.entry {r : HostBox.Request obs} {q : Node obs} (ok : enter p r = some q) :
    Sourced p q.ctrl := by
  obtain ⟨f,c,t,opened⟩ := open_iff.mp ok
  obtain ⟨_,_,_,path⟩ := opened.arrived
  exact (Sourced.begin opened.initial).live path

theorem Sourced.current (src : Sourced p s) (stack : s.live.stack = .block w :: k) :
    ∃ root, ComesFrom p s.live.fid root ∧ Inside root w.body := by
  obtain ⟨root,found,h⟩ := src.1
  rw [stack] at h
  exact ⟨root,found,h.head⟩

theorem Sourced.link (src : Sourced p s) (stack : s.live.stack = .block w :: k)
    (read : Raw.machine.fetch w = some (st,next))
    (hit : edge ∈ atSite st.site st.kind) :
    ∃ f, p.fns[s.live.fid]? = some f ∧ edge ∈ edges f := by
  obtain ⟨root,⟨f,found,body⟩,up⟩ := src.current stack
  change (w.body[w.pc]?).map _ = _ at read
  obtain ⟨_,pos,eq⟩ := Option.map_eq_some_iff.mp read
  cases eq
  refine ⟨f,found,?_⟩
  simp only [edges,body,Option.getD_some]
  exact up.contains (statement (List.mem_of_getElem? pos) hit)

def Invokes (p : Schema.Program) (i : Nat) : Raw.Op → Prop
  | .call j _ _ _ => Chain p i j
  | _ => True

theorem invoked (lock : Bool) (chain : Chain p i j) :
    Invokes p i (Raw.invoke p a j lock) := by
  unfold Raw.invoke
  repeat' first | trivial | exact chain | split

theorem Sourced.invokes (src : Sourced p s) (stack : s.live.stack = .block w :: k)
    (read : Raw.machine.fetch w = some (st,next)) :
    Invokes p s.live.fid (Raw.plan p a st) := by
  have atStmt := fun edge => src.link (edge := edge) stack read
  obtain ⟨kind,site,span⟩ := st
  cases kind <;> simp only [Raw.plan]
  case Call dst callee args ghosts =>
    obtain ⟨j⟩ := callee
    obtain ⟨f,h,d⟩ := atStmt ⟨.call,site,j⟩ (by simp [atSite])
    exact invoked _ (.single h d)
  case WithLock dst val j args =>
    obtain ⟨f,h,d⟩ := atStmt ⟨.lock,site,j⟩ (by simp [atSite])
    exact invoked _ (.single h d)
  all_goals try unfold Raw.atom
  all_goals repeat' first | trivial | split

#print axioms Sourced.run
#print axioms Sourced.live
#print axioms Sourced.entry
#print axioms Sourced.current
#print axioms Sourced.link
#print axioms Sourced.invokes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
