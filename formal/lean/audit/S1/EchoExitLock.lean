import EchoExitRun

/-! Give the callback the two words produced by this round and keep the
    same worker store across publication. The acquired mutex contents
    may differ from those seen in any previous round. -/
namespace Makoto.S1.HostLive.EchoExit
open Schema Raw Full Goal EchoLockStep EchoLock
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt}
  {a b c : Span} {sp : Nat → Span} {atomic : EchoCounter.Site → Stmt}
  {s : Store} {z : Config Window} {got sent : Int}
  {i j tag : Nat} {pool : EchoLock.Pool} {old : EchoLock.V} {budget : Raw.Budget} {n : Nat}

private theorem loadWord {l : Nat} {v : Int} (read : s.locals[l]? = some (Record.word v)) :
    load s ⟨l,[]⟩ = some (Record.word v) := by
  simp [load,Full.locate,resolve,Full.get,read,EchoReceive.numberLive,guard]

theorem Link.acquire (link : Link p f x stmt a b c sp atomic)
    (pc : z.live.stack = x.atLock) (positive : 0 < i)
    (left : s.locals[16]? = some (Record.word got)) (right : s.locals[17]? = some (Record.word sent))
    (first : Record.Word got) (second : Record.Word sent)
    (present : pool.cells.read i = some ⟨.mutex,2,old⟩) (valid : StatsRefinement.Valid p 2 old)
    (depth : 2 ≤ budget.depth) (steps : 26 ≤ budget.steps) (fuel : 26 ≤ n)
    (scheduler : EchoLock.Machine) (model : EchoLock.Model) (task t : Nat) (k : EchoLock.K) :
    let frame := worker i j tag s
    let q := EchoLock.Request.mk i (Record.word got) (Record.word sent)
    let up := EchoLock.suspended z ⟨x.loop.body,17⟩ x.tail
    let total := Context.budget up budget
    ∃ r ack o code,
      let new := Record.recValue r ack got sent
      let post := EchoLock.publish pool task t frame k i new
      let resumed := Context.resume up o.state.ticks
      old = stats r ack ∧ EchoLock.capture p stmt frame = some q ∧
      Evidence p budget n q old new Full.unit o ∧ StatsRefinement.Valid p 2 new ∧
      (∀ outcome, Tasks.Fire scheduler pool task t (EchoLock.request model p budget n stmt frame k)
        outcome ↔ outcome = .running post) ∧
      post.cells.read i = some ⟨.mutex,2,new⟩ ∧
      post.tasks.read task = some (.live t (Stacks.resume k frame)) ∧
      Raw.step machine p total {} z = ⟨.call,.running,child up code⟩ ∧
      Context.Unlock machine p total (child up code) resumed o.choices ∧
      resumed.live.stack = afterLock x ∧ FixedSlots.Active p f (slots i j tag) resumed.live.stack := by
  intro frame q up total
  obtain ⟨_,_,_,_,h⟩ := Record.structural link.recorder
  have ok : EchoLock.capture p stmt frame = some q :=
    EchoShared.locked link.lock.shared link.lock.exactSite positive (loadWord left)
      (loadWord right) (by simp [Record.word,number,fits,first,second]) j tag
  obtain ⟨r,ack,rfl,hr,ha,_⟩ := (StatsRefinement.valid_iff h.stats).mp valid
  obtain ⟨new,o,code,refined,evidence,fired,call,unlock⟩ :=
    Record.completes h link.lock.fetched (stack := x.tail) pc ok present valid depth steps fuel
      scheduler model task t k
  have observed : EchoLock.run p budget n q (stats r ack) = .ok (new,Full.unit) := by
    have exec : Calls.enter p 13 (arguments q (stats r ack)) budget n = .success o := evidence.execution
    simp only [EchoLock.run,exec,evidence.exclusive,evidence.result]
  rw [(Record.changes (q := q) (x := got) (y := sent) h rfl rfl hr ha first second
    depth steps fuel).1] at observed
  cases observed
  exact ⟨r,ack,o,code,rfl,ok,evidence,refined,fired,EchoLock.contents (q := q),
    EchoLock.resumed (q := q),call,unlock,rfl,link.lock.continuation pc call i j tag o.state.ticks⟩

#print axioms Link.acquire
end Makoto.S1.HostLive.EchoExit
