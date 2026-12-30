import HostTypedForkCaller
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

variable {x : System Raw.Window Raw.Full.Value} {cfg mid last : Raw.Config Raw.Window}
    {out : Calls.Good} {fuel : Nat}

def leftOver (b : Raw.Budget) (q : Raw.Config Raw.Window) : Raw.Budget :=
  {b with steps := b.steps - (q.ticks + 1)}

def awake (p : Schema.Program) (b : Raw.Budget) (q : Raw.Config Raw.Window) (used : Nat) :=
  let resumePC := (Raw.step Raw.machine p b {moreTasks := true, switches := true} q).state
  {resumePC with ticks := used + (q.ticks + 1)}

def AtReturn (x : System Raw.Window Raw.Full.Value) (p : Schema.Program)
    (b : Raw.Budget) (last : Raw.Config Raw.Window) (out : Calls.Good)
    (z : System Raw.Window Raw.Full.Value) :=
  z.pool.current.id = x.pool.current.id ∧ z.pool.stop = .live ∧ z.pool.rest = [] ∧
  z.pool.spent = out.state.ticks + (last.ticks + 1) ∧
  z.pool.log = (x.pool.current.id,.data out.value) ::
    (x.pool.current.id,.handle (some x.pool.next)) :: x.pool.log ∧
  z.stack x.pool.next = none ∧
  ∃ q, z.stack z.pool.current.id = some q ∧
    {q with ticks := z.pool.spent} = awake p b last out.state.ticks

theorem awakeAt {xs : List (Network.Answer Raw.Full.Value)}
    (path : Path p b codes x cfg last (request true) (consume x.pool.next) xs)
    (op : command Raw.machine p cfg = .spawn tr.fid)
    (time : (beforeJoin p b codes x (request true) xs).pool.spent = last.ticks)
    (done : Delivered p b codes x last (request true) (consume x.pool.next) xs out) :
    AtReturn x p b last out (run Raw.machine p b codes x
      (request true :: (xs ++ consume x.pool.next :: supply unit out.value out.choices))) := by
  obtain ⟨pending,who,_⟩ := reached path op
  obtain ⟨live,_,_,_,_,rest,_⟩ := pending
  obtain ⟨⟨pool,gone,still⟩,log⟩ := done
  unfold AtReturn
  rw [pool]
  refine ⟨?_,?_,rfl,?_,?_,gone,_,still,?_⟩
  · simp [joined,waiting,who]
  · exact live
  · simp only [joined,time]
  · rw [pool] at log
    exact log
  · simp [joined,awake,event,path.what,advise,switches,liveOthers,rest,time,consume,encode]

#print axioms awakeAt
end Makoto.S1.Cooperative.Network.Typed.Fork
