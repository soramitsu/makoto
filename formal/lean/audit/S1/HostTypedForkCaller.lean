import HostTypedForkBetween
import HostTypedFloor
import HostTypedRejoinSite
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s t : Calls.State} {tr : Spawn.Transfer} {h : Rejoin.Handle} {id n : Nat}
    {codes : Codes Raw.Full.Value}

variable {mid : Raw.Config C} {m : Calls.State} {k dst : Nat}

structure Caller (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (x : System C Raw.Full.Value) (f : Func) (tr : Spawn.Transfer)
    (cfg mid last : Raw.Config C) (s m t : Calls.State) (h : Rejoin.Handle)
    (n k dst : Nat) : Prop where
  ready : Ready x cfg b
  read : Spawn.atSite cur p cfg s = some tr
  early : Protected cur p f b n (following cur p b x cfg) tr.parent mid m tr.dst
  choice : Rejoin.select cur p mid m tr x.pool.next = some h
  fits : mid.ticks + 1 ≤ b.steps
  late : Protected cur p f b k (enterArm cur p b mid) m last t h.slot
  join : Rejoin.destination cur p last t tr h x.pool.next = some dst
  room : last.ticks + 1 ≤ b.steps

variable {x : System Raw.Window Raw.Full.Value} {cfg mid last : Raw.Config Raw.Window}

/-- The scheduler's handle comes from the fork. The handle match,
    callee slot and consuming join come from decoded statements. -/
theorem callerPath
    (caller : Caller Raw.machine p b x f tr cfg mid last s m t h n k dst)
    (code : Codes Raw.Full.Value) :
    ∃ xs : List (Network.Answer Raw.Full.Value), xs.length = n + 1 + k ∧
      Path p b code x cfg last (request true) (consume x.pool.next) xs ∧
      (beforeJoin p b code x (request true) xs).pool.spent = last.ticks := by
  have a := caller.ready
  have atQ := continues caller.read a code
  obtain ⟨xs,len,localSteps,after⟩ := between atQ caller.early.live caller.choice
    caller.fits caller.late.live code
  have grant := alone (a := request true) (codes := code) a.live a.atFork
    (Spawn.checked caller.read).command rfl a.room a.clear a.solo a.parent a.fresh a.high
  rw [if_pos (show (request true).allocation = true from rfl)] at grant
  obtain ⟨_,who,_⟩ := through grant.1 localSteps
  obtain ⟨pool,_⟩ := forked (a := request true) (codes := code) a.live a.atFork
    (Spawn.checked caller.read).command rfl a.room
  have same : (beforeJoin p b code x (request true) xs).pool.current = x.pool.current := by
    refine who.trans ?_
    rw [pool]
    simp [request,spawn,save,answer,a.solo,liveOthers]
  change Here (beforeJoin p b code x (request true) xs) last at after
  refine ⟨xs,len,⟨a.live,a.atFork,rfl,a.room,a.clear,a.solo,a.parent,a.fresh,a.high,rfl,
    localSteps,?_,(Rejoin.located caller.join).command,rfl,?_,rfl⟩,after.2.2⟩
  · rw [← same]
    exact after.2.1
  · rw [after.2.2]
    exact caller.room

#print axioms callerPath
end Makoto.S1.Cooperative.Network.Typed.Fork
