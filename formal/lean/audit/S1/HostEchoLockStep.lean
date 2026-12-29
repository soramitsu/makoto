import HostEchoLockReady
import EchoRecordSchedule

/-! One lock operation of the decoded connection handler, conditional on
    reaching it with live word arguments and a valid mutex at acquisition.
    Keep the caller's handle table through the nested callback, publish
    the exact saturated pair and resume at the original continuation. -/
namespace Makoto.S1.HostLive.EchoLockStep
open Schema Raw Full EchoLock
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6144

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt} {next : Window}
  {st : Static.St} {s : Store} {i j tag : Nat} {c : EchoLock.Cursor}
  {b : Raw.Budget} {n : Nat} {pool : EchoLock.Pool} {old : V}

theorem Site.continuation (site : Site p f x stmt next)
    (pos : c.live.stack = x.atLock) {total : Raw.Budget} {code : Block}
    (call : Raw.step machine p total {} c = ⟨.call,.running,child (suspended c next x.tail) code⟩)
    (i j tag ticks : Nat) :
    FixedSlots.Active p f (slots i j tag)
      (Context.resume (suspended c next x.tail) ticks).live.stack := by
  have active : FixedSlots.Active p f (slots i j tag) c.live.stack := pos.symm ▸ site.active i j tag
  have kept := FixedSlots.advance (c := c) active total {}
  rw [call] at kept
  obtain ⟨_,_,up,head,ready⟩ := kept
  cases head
  exact ready

def Progress (p : Schema.Program) (f : Func) (x : Point) (stmt : Stmt) (next : Window) : Prop :=
  ∀ {c : EchoLock.Cursor} {st : Static.St} {s : Store} {i j tag : Nat}
    {pool : EchoLock.Pool} {old : V} {b : Raw.Budget} {n : Nat},
    c.live.fid = 7 → c.live.stack = x.atLock →
    Static.Models p (ThreadQuestions.erase p f) st s →
    st.ready ⟨16,[]⟩ = true → st.ready ⟨17,[]⟩ = true → 0 < i →
    pool.cells.read i = some ⟨.mutex,2,old⟩ → StatsRefinement.Valid p 2 old →
    2 ≤ b.depth → 26 ≤ b.steps → 26 ≤ n →
    ∀ (m : EchoLock.Machine) (model : EchoLock.Model) (task t : Nat) (k : EchoLock.K),
    let frame := worker i j tag s
    let up := suspended c next x.tail
    let total := Context.budget up b
    ∃ r a got put o code,
      let q := Request.mk i (Record.word got) (Record.word put)
      let new := Record.recValue r a got put
      let post := publish pool task t frame k i new
      let resumed := Context.resume up o.state.ticks
      old = stats r a ∧ Record.Word got ∧ Record.Word put ∧
      capture p stmt frame = some q ∧
      Calls.lend p (fun _ => false) s 1 [⟨1,.Ref⟩,⟨2,.Ref⟩]
        [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩] =
        some ([q.got,q.put],[(1,some ⟨16,[]⟩),(2,some ⟨17,[]⟩)],[],s) ∧
      Evidence p b n q old new Full.unit o ∧ StatsRefinement.Valid p 2 new ∧
      (∀ outcome, Tasks.Fire m pool task t (EchoLock.request model p b n stmt frame k) outcome ↔
        outcome = .running post) ∧
      post.cells.read i = some ⟨.mutex,2,new⟩ ∧
      (∀ l, l ≠ i → post.cells.read l = pool.cells.read l) ∧
      post.tasks.read task = some (.live t (Stacks.resume k frame)) ∧
      Raw.step machine p total {} c = ⟨.call,.running,child up code⟩ ∧
      Context.Unlock machine p total (child up code) resumed o.choices ∧
      resumed.live.fid = 7 ∧ resumed.live.stack = .block next :: x.tail ∧
      FixedSlots.Active p f (slots i j tag) resumed.live.stack

theorem progress (site : Site p f x stmt next) (recorder : Record.recognized p = true) :
    Progress p f x stmt next := by
  intro c st s i j tag pool old b n fid pos model left right positive present valid depth steps fuel
    m driver task t k
  obtain ⟨callback,record,fp,gp,h⟩ := Record.structural recorder
  obtain ⟨v,w,ok,lent⟩ := site.capture positive j tag model left right
  obtain ⟨got,put,first,second,hg,hp⟩ := Record.numbers ok
  change v = Record.word got at first
  change w = Record.word put at second
  subst v w
  let q := Request.mk i (Record.word got) (Record.word put)
  obtain ⟨r,a,rfl,hr,ha,_⟩ := (StatsRefinement.valid_iff h.stats).mp valid
  obtain ⟨new,o,code,refined,evidence,firing,call,unlock⟩ :=
    Record.completes h site.fetched (stack := x.tail) pos ok present valid depth steps fuel m driver task t k
  have observed : EchoLock.run p b n q (stats r a) = .ok (new,Full.unit) := by
    have exec : Calls.enter p 13 (arguments q (stats r a)) b n = .success o := evidence.execution
    simp only [EchoLock.run,exec,evidence.exclusive,evidence.result]
  have exactRun := (Record.changes (q := q) (x := got) (y := put) h rfl rfl hr ha hg hp depth steps fuel).1
  rw [exactRun] at observed
  cases observed
  refine ⟨r,a,got,put,o,code,rfl,hg,hp,ok,lent,evidence,refined,firing,?_,?_,?_,call,unlock,fid,rfl,?_⟩
  · exact contents (q := q)
  · exact fun _ other => otherCell (q := q) other
  · exact EchoLock.resumed (q := q)
  · exact site.continuation pos call i j tag o.state.ticks

def verifyBytes (bs : List UInt8) :=
  (EchoLock.decode bs).any fun p => check p && Record.recognized p

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p f x stmt next, Raw.decodeAll bs = some p ∧ (∀ q, Raw.Represents bs q ↔ q = p) ∧
      Site p f x stmt next ∧ stmt = ⟨kind,47,stmt.span⟩ ∧ Progress p f x stmt next := by
  obtain ⟨p,read,valid⟩ := (Option.any_eq_true ..).mp ok
  rw [EchoLock.decodeExact] at read
  obtain ⟨shape,record⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨f,x,stmt,next,site⟩ := verified shape
  exact ⟨p,f,x,stmt,next,read,Raw.uniqueAt read,site,siteExact site.exactSite,progress site record⟩

#print axioms progress
#print axioms checked
end Makoto.S1.HostLive.EchoLockStep
