import EchoManyAccept

/-! The journal identifies every completed task. Its reports determine the
    exact mutex tally and its length determines the atomic cell. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
open Schema Raw Full Goal Capture Tasks Tasks.Rights
open Single (cells worker parent sender fuel)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Session where
  id : TaskId
  socket : Int
  reports : List Event

structure State (obs : Machine.Obs) where
  pool : Joint.Pool
  caller : Store
  io : IOState obs
  prior : Int
  history : List Session

variable {obs : Machine.Obs} {z : State obs} {listener fd : Int} {cap n : Nat}

def State.ids (z : State obs) := z.history.map Session.id
def State.sockets (z : State obs) := z.history.map Session.socket
def State.reports (z : State obs) := z.history.flatMap Session.reports
def State.next (z : State obs) := z.pool.tasks.next
def State.source (z : State obs) (fd : Int) := rearm z.pool fd

structure Account (listener : Int) (cap n : Nat) (z : State obs) : Prop where
  wait : Waiting z.caller listener cap n
  ready : Ready z.pool n (rx z.reports) (tx z.reports) (detached z.prior)
  length : z.history.length = n
  distinct : z.ids.Nodup
  exactId : ∀ i, i ∈ z.ids ↔ z.pool.tasks.read i = some (.done 14 Full.unit)

theorem Account.noTickets (h : Account listener cap n z) {i : TaskId} {x : Rights.Ticket}
    (held : Holds owns z.pool i x) :
    i = mainId ∧ (x = cells.mu.ticket ∨ x = cells.atom.ticket) := by
  obtain ⟨tag,q,live,perm⟩ := held
  by_cases main : i = mainId
  · subst i
    obtain ⟨rfl,rfl⟩ := Thread.live.inj (Option.some.inj (live.symm.trans h.ready.live))
    exact ⟨rfl,by
      simpa [owns,detached,EchoParent.Cells.parent,HostSpawn.permits,SharedCells.rights] using perm⟩
  · cases h.ready.archived i _ main live

def beginAt (listener : Int) (cap : Nat) (w : IOState obs) : State obs :=
  ⟨(Single.pool 0).resume mainId 10 (detached 0),initialParent listener cap,w,0,[]⟩

theorem first (pos : 0 ≤ listener) (typed : Data.inRange .I64 listener = true)
    (cap : Nat) (w : IOState obs) : Account listener cap 0 (beginAt listener cap w) := by
  have h := seed 0
  refine ⟨waiting pos typed cap,⟨h.good.resume h.live (fun _ a => a),
    ⟨h.valid.tasks.replace h.live ⟨fun _ => rfl,rfl⟩,h.valid.cells⟩,rfl,?_,h.stats,h.counter,h.order⟩,
    rfl,.nil,?_⟩
  · intro i t away seen
    exact h.archived i t away (by simpa [beginAt,Tasks.Pool.resume,Table.put,away] using seen)
  · intro i
    by_cases eq : i = 1 <;>
      simp [State.ids,beginAt,Single.pool,Tasks.Pool.resume,Table.push,Table.put,Table.empty,mainId,eq]

def afterClose (w : IOState obs) : IOState obs :=
  ⟨EchoClose.charged w.world,Machine.tail w.tape⟩

def post (z : State obs) (fd : Int) (v : Joint.Pool) (up : Store)
    (w : IOState obs) (es : List Event) : State obs :=
  ⟨v,up,afterClose w,fd,z.history ++ [⟨z.next,fd,es⟩]⟩

theorem nextAccount {v : Joint.Pool} {w : IOState obs} {up : Store} {es : List Event}
    (old : Account listener cap n z) (wait : Waiting up listener cap (n+1))
    (ready : Ready v (n+1) (rx z.reports + rx es) (tx z.reports + tx es) (detached fd))
    (finished : v.tasks.read z.next = some (.done 14 Full.unit))
    (kept : Keeps (z.source fd) v) :
    Account listener cap (n+1) (post z fd v up w es) := by
  have fresh : z.next ∉ z.ids := by
    intro mem
    have lt := (old.ready.valid.tasks.2 _ _ ((old.exactId z.next).mp mem)).1.2
    exact Nat.lt_irrefl _ lt
  have history : (post z fd v up w es).reports = z.reports ++ es := by
    simp [post,State.reports]
  have ids : (post z fd v up w es).ids = z.ids ++ [z.next] := by simp [post,State.ids]
  refine ⟨wait,?_,by simp [post,old.length],?_,?_⟩
  · rw [history,show rx (z.reports ++ es) = rx z.reports + rx es from by simp [rx],
      show tx (z.reports ++ es) = tx z.reports + tx es from by simp [tx]]
    exact ready
  · rw [ids,List.nodup_append]
    exact ⟨old.distinct,by simp,by simp; rintro i mem rfl; exact fresh mem⟩
  · intro i
    rw [ids,List.mem_append,List.mem_singleton,old.exactId]
    change _ ↔ v.tasks.read i = _
    by_cases newId : i = z.next
    · subst i; simp [finished]
    by_cases main : i = mainId
    · subst i; simp [old.ready.live,ready.live,newId]
    · have same : v.tasks.read i = z.pool.tasks.read i :=
        (kept i main newId).trans (by simp [State.source,rearm,Tasks.Pool.resume,Table.put,main])
      simp [same,newId]

#print axioms nextAccount
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
