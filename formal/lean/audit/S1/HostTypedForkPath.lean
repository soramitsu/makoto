import HostTypedForkResult
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full Raw.Full.Goal
variable {p : Schema.Program} {b : Raw.Budget} {codes : Codes Raw.Full.Value}
    {x : System Raw.Window Raw.Full.Value} {first last : Raw.Config Raw.Window}
    {fork join : Answer Raw.Full.Value} {xs : List (Answer Raw.Full.Value)}
    {fid : Nat} {args : List Raw.Full.Value}

def beforeJoin (p : Schema.Program) (b : Raw.Budget) (codes : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (fork : Answer Raw.Full.Value)
    (xs : List (Answer Raw.Full.Value)) :=
  Network.run Raw.machine p b codes x (fork :: xs)

structure Path (p : Schema.Program) (b : Raw.Budget) (codes : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (first last : Raw.Config Raw.Window)
    (fork join : Answer Raw.Full.Value) (xs : List (Answer Raw.Full.Value)) : Prop where
  live : x.pool.stop = .live
  atFork : x.stack x.pool.current.id = some first
  paid : fork.localStep.failed = false
  room : x.pool.spent + 1 ≤ b.steps
  clear : x.pool.locks = []
  solo : x.pool.rest = []
  parent : x.pool.current.result = none
  fresh : x.pool.current.id < x.pool.next
  high : 1 < x.pool.next
  grant : fork.allocation = true
  steps : LocalSteps Raw.machine p b codes (tick Raw.machine p b codes x fork) xs
  atJoin : (beforeJoin p b codes x fork xs).stack x.pool.current.id = some last
  what : command Raw.machine p last = .sync .TaskJoin
  valid : join.localStep.failed = false
  fits : (beforeJoin p b codes x fork xs).pool.spent + 1 ≤ b.steps
  handle : join.arg = x.pool.next

theorem reached (path : Path p b codes x first last fork join xs)
    (op : command Raw.machine p first = .spawn fid) :
    let y := beforeJoin p b codes x fork xs
    Pending Raw.machine p fid x.pool.next y ∧ y.pool.current = x.pool.current ∧
      y.pool.log = (x.pool.current.id,.handle (some x.pool.next)) :: x.pool.log := by
  have yes := alone (codes := codes) path.live path.atFork op path.paid path.room
    path.clear path.solo path.parent path.fresh path.high
  rw [if_pos path.grant] at yes
  obtain ⟨pending,who,events⟩ := through yes.1 path.steps
  obtain ⟨pool,_⟩ := forked (codes := codes) path.live path.atFork op path.paid path.room
  refine ⟨pending,who.trans ?_,events.trans yes.2⟩
  rw [pool]
  simp [spawn,answer,save,path.grant,path.solo,liveOthers]

def Delivered (p : Schema.Program) (b : Raw.Budget) (codes : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (last : Raw.Config Raw.Window)
    (fork join : Answer Raw.Full.Value) (xs : List (Answer Raw.Full.Value))
    (out : Calls.Good) :=
  let y := beforeJoin p b codes x fork xs
  let z := Network.run Raw.machine p b codes x
    (fork :: (xs ++ join :: supply unit out.value out.choices))
  Received Raw.machine p b y.pool last join x.pool.next out.value out.state.ticks z ∧
    z.pool.log = (x.pool.current.id,.data out.value) ::
      (x.pool.current.id,.handle (some x.pool.next)) :: x.pool.log

theorem pathResult {fuel : Nat} {input : Calls.Oracle} {out : Calls.Good}
    (path : Path p b codes x first last fork join xs)
    (op : command Raw.machine p first = .spawn fid)
    (ok : Calls.enter p fid args (balance b (beforeJoin p b codes x fork xs).pool)
      fuel input = .success out) : Delivered p b codes x last fork join xs out := by
  obtain ⟨pending,who,events⟩ := reached path op
  have hit := path.atJoin
  rw [← who] at hit
  have got := joinResult (codes := codes) pending hit path.what path.valid path.fits path.handle ok
  unfold Delivered
  simp only [Network.run,List.foldl_cons,List.foldl_append]
  refine ⟨got,?_⟩
  change (Network.run Raw.machine p b codes (beforeJoin p b codes x fork xs)
    (join :: supply unit out.value out.choices)).pool.log = _
  rw [got.1]
  simp [joined,waiting,picked,who,events]

#print axioms reached
#print axioms pathResult
end Makoto.S1.Cooperative.Network.Typed.Fork
