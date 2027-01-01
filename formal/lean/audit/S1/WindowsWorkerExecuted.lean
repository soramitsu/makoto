import WindowsWorkerRoute
import WindowsWorkerCut

/-! Split the typed worker at its last instruction, retaining the same
    answer list and accounting for the ticks spent by its parent. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {code : Codes Raw.Full.Value}
    {x : System Raw.Window Raw.Full.Value} {cfg last : Raw.Config Raw.Window}
    {xs : List (Network.Answer Raw.Full.Value)}
    {out : Calls.Good} {fuel : Nat} {input : Calls.Oracle}

def untilReturn (xs : List (Network.Answer Raw.Full.Value)) (id : Nat)
    (pre : List (Network.Answer Raw.Full.Value)) :=
  request true :: (xs ++ consume id :: pre)

def sleeper (s : Pool Raw.Full.Value) : Thread Unit Raw.Full.Value :=
  ⟨waiting s.current s.next,()⟩

def Executed (p : Schema.Program) (b : Raw.Budget) (code : Codes Raw.Full.Value)
    (x : System Raw.Window Raw.Full.Value) (xs : List (Network.Answer Raw.Full.Value))
    (out : Calls.Good) (before : List (Network.Answer Raw.Full.Value))
    (a : Network.Answer Raw.Full.Value) (q : Raw.Config Raw.Window) :=
  let z := run Raw.machine p b code x before
  (∃ pre, supply unit out.value out.choices = pre ++ [a] ∧ before = untilReturn xs x.pool.next pre) ∧
    Replies xs x.pool.next out = before ++ [a] ∧ a.value = out.value ∧
    z.pool.current.id = x.pool.next ∧ z.pool.rest = [sleeper x.pool] ∧
    z.pool.log = (x.pool.current.id,.handle (some x.pool.next)) :: x.pool.log ∧
    Registry.Simulation.Results.waitingFor z.pool = some (sleeper x.pool) ∧
    z.pool.stop = .live ∧ z.stack z.pool.current.id = some q ∧
    (Registry.Simulation.event Raw.machine p b z.pool a q).status = .returned

theorem executed {fid : Nat} {args : List Raw.Full.Value}
    (steps : Route p b code x cfg last xs fid)
    (worker : Calls.enter p fid args (leftOver b last) fuel input = .success out) :
    ∃ before a q, Executed p b code x xs out before a q := by
  obtain ⟨_,_,_,who,log,pool,live,_,child,time⟩ := steps
  let w := childAt p b code x xs
  obtain ⟨pre,a,q,splitRun,value,cut⟩ := returnCut worker code w live child
  unfold w at cut
  rw [time] at cut
  obtain ⟨current,rest,events,now,seen,done⟩ := cut
  let before := untilReturn xs x.pool.next pre
  have same : run Raw.machine p b code x before = run Raw.machine p b code w pre := by
    simp only [before,untilReturn,w,childAt,beforeJoin,run,List.foldl_cons,List.foldl_append]
  unfold w at same
  refine ⟨before,a,q,?_⟩
  unfold Executed
  rw [same]
  refine ⟨⟨pre,splitRun,rfl⟩,?_,value,?_,?_,?_,?_,now,seen,done⟩
  · simp [Replies,before,untilReturn,splitRun]
  · rw [current,pool]; rfl
  · rw [rest,pool]; simp only [picked,who,sleeper]
  · rw [events,pool]; exact log
  · simp [Registry.Simulation.Results.waitingFor,rest,current,pool,picked,waiting,who,sleeper]

#print axioms executed
end Makoto.S1.Cooperative.Network.Typed.Fork
