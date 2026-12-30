import HostTaskReplyArrival

/-! Charge each fetched instruction once. Popping a completed
    block and returning to the loop header both cost zero ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}
variable {m : Marks} {wt : Raw.Window} {rest : Raw.Spine Raw.Window} {s : Stmt}
    {stage done : Post.Config}

def atStack (k : Raw.Spine Raw.Window) (n : Nat) : Post.Config :=
  ⟨⟨10,k,false,false⟩,[],n⟩

def arm (body : Raw.Block) (l : Raw.Loop) (outer : Raw.Window) (i n : Nat)
    (inner : Raw.Block) (pc : Nat) :=
  atStack (.block ⟨inner,pc⟩ :: (cursor body l outer i n).live.stack) n

def top (l : Raw.Loop) (outer : Raw.Window) (n : Nat) :=
  atStack [.loop l .top false,.block outer] n

theorem step {mark : Raw.Mark} {tail : Raw.Spine Raw.Window}
    (read : body[i]? = some s) (atSite : Post.op s = some k)
    (time : n < b.steps)
    (act : Raw.act Raw.machine b
      (atStack (.block ⟨body,i+1⟩ :: tail) (n+1)) (Raw.plan p (Post.advice j k) s) =
        ⟨mark,.running,done⟩) :
    Post.walk p b j (k :: xs) (atStack (.block ⟨body,i⟩ :: tail) n) =
      Post.walk p b j xs done := by
  let t := atStack (.block ⟨body,i⟩ :: tail) n
  have fetch : Raw.machine.fetch ⟨body,i⟩ = some (s,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  have site : Post.here t.live.stack = some k := by simp [t,atStack,Post.here,fetch,atSite]
  have room : spent Raw.machine b t = false := by simp [t,atStack,spent,fetch,Nat.not_le.mpr time]
  have one : (Post.advice j k).moreTasks = false := by unfold Post.advice;split <;> rfl
  have edge : Raw.step Raw.machine p b (Post.advice j k) t = ⟨mark,.running,done⟩ := by
    rw [Static.fetched' (c := t) (k := tail) rfl fetch (show t.ticks < b.steps from time) one]
    exact act
  change Post.walk p b j (k :: xs) t = _
  rw [Post.walk,site,room,edge,beq_self_eq_true]
  rfl

theorem pop (empty : body[i]? = none) :
    Post.walk p b j (0 :: xs) (atStack (.block ⟨body,i⟩ :: rest) n) =
      Post.walk p b j xs (atStack rest n) := by
  have fetch : Raw.machine.fetch ⟨body,i⟩ = none := by simp [Raw.machine,Raw.advance,empty]
  rw [Post.walk]
  simp only [atStack,Post.here,spent,Raw.step,Raw.dispatch,fetch]
  rfl

theorem header (site : l.site = 32) :
    Post.walk p b j [32] (atStack [.loop l .body false,.block outer] n) =
      some (top l outer n) := by
  rw [Post.walk]
  simp only [atStack,Post.here,site]
  rfl

#print axioms step
#print axioms pop
#print axioms header
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
