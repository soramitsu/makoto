import EchoWorkerCapture
import EchoExitLock

/-! At acquisition, the two worker counts determine the exact new
    value and the real lock task resumes on the worker's original store. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Posting
open Schema Raw Full Goal EchoLockStep
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt} {next : Window}
    {s t mid : Store} {i j tag : Nat} {c : EchoLock.Cursor}
    {b : Raw.Budget} {n : Nat} {pool : EchoLock.Pool} {old : EchoLock.V}
    {r : Record} {fd : Int} {obs : Machine.Obs} {xs : List Int} {u : Nat}
    {w : IOState obs} {out : EchoBuffer.Result (IOState obs)} {input : Calls.Oracle}
    {send : EchoBuffer.Send (IOState obs)}

def Publishes (p : Schema.Program) (f : Func) (x : Point) (stmt : Stmt) (next : Window)
    (s : Store) (r : Record) : Prop :=
  ∀ {c : EchoLock.Cursor} {i j tag : Nat} {pool : EchoLock.Pool} {old : EchoLock.V}
    {b : Raw.Budget} {n : Nat},
    c.live.fid = 7 → c.live.stack = x.atLock → 0 < i →
    pool.cells.read i = some ⟨.mutex,2,old⟩ → StatsRefinement.Valid p 2 old →
    2 ≤ b.depth → 26 ≤ b.steps → 26 ≤ n →
    ∀ (m : EchoLock.Machine) (model : EchoLock.Model) (task t : Nat) (k : EchoLock.K),
      let frame := worker i j tag s
      let up := EchoLock.suspended c next x.tail
      let total := EchoLock.Context.budget up b
      ∃ recv sent o code,
        let new := EchoLock.Record.recValue recv sent r.received.length r.acknowledged.length
        let post := EchoLock.publish pool task t frame k i new
        let resumed := EchoLock.Context.resume up o.state.ticks
        old = EchoLock.stats recv sent ∧ EchoLock.capture p stmt frame = some (report i r) ∧
        EchoLock.Evidence p b n (report i r) old new Full.unit o ∧ StatsRefinement.Valid p 2 new ∧
        (∀ outcome, Tasks.Fire m pool task t (EchoLock.request model p b n stmt frame k) outcome ↔
          outcome = .running post) ∧
        post.cells.read i = some ⟨.mutex,2,new⟩ ∧
        (∀ l, l ≠ i → post.cells.read l = pool.cells.read l) ∧
        post.tasks.read task = some (.live t (Stacks.resume k frame)) ∧
        Raw.step machine p total {} c = ⟨.call,.running,EchoLock.child up code⟩ ∧
        EchoLock.Context.Unlock machine p total (EchoLock.child up code) resumed o.choices ∧
        resumed.live.fid = 7 ∧ resumed.live.stack = .block next :: x.tail ∧
        FixedSlots.Active p f (slots i j tag) resumed.live.stack

theorem Counts.publish {a b c : Schema.Span} {sp : Nat → Schema.Span}
    {atomic : EchoCounter.Site → Stmt} (h : Counts s r)
    (link : EchoExit.Link p f x stmt a b c sp atomic) :
    Publishes p f x stmt ⟨x.loop.body,17⟩ s r := by
  intro z i j tag pool old budget n fid pos positive present valid depth steps fuel m driver task t k
  obtain ⟨_,got,put,_⟩ := h.legal
  obtain ⟨recv,sent,o,code,prior,ok,evidence,refined,firing,cell,taskOk,call,unlock,resume,active⟩ :=
    link.acquire (j := j) (tag := tag) pos positive h.received h.sent (small got) (small put)
      present valid depth steps fuel m driver task t k
  exact ⟨recv,sent,o,code,prior,ok,evidence,refined,firing,cell,
    fun _ other => EchoLock.otherCell (q := report i r) other,taskOk,call,unlock,fid,resume,active⟩

#print axioms Counts.publish
end Makoto.S1.HostLive.StaticFlow.Worker.Posting
