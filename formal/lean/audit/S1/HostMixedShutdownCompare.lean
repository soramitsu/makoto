import HostMixedShutdownLoad

/-! Evaluate the comparison and branch from the two live operands. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Mutex.Accept
open Listener.Positive
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total n i : Nat} {b : Raw.Budget} {s : Store} {v w a : Mutex.Start}

variable {z : Spans}

open Raw

theorem putStep {rv : Schema.Rvalue} {m : Calls.State} {obs : Machine.Obs}
    {world : Effects.World} {t : Machine.Tape obs} {value : Raw.Full.Value}
    (who : EchoParent.Caller p f m) (space : EchoCounter.writable s i)
    (eval : Raw.Full.compute s rv = .ok (value,s)) (live : value.live = true) :
    Machine.perform p (EchoParent.action m s world t) (.Let i rv) =
      .ok {data := EchoParent.action m (EchoReceive.put s i value) world t} := by
  have ran : Full.perform f s (.Let i rv) = .ok {data := EchoReceive.put s i value} := by
    rw [Full.perform,eval]
    change (do return {data := ← must (Full.assign s ⟨i,[]⟩ value)} : Raw.Full.X Raw.Full.Change) = _
    rw [(EchoCounter.installed space live).1]
    rfl
  simp only [EchoParent.action,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,
    Calls.perform,who.active,who.fn,must,_root_.Bind.bind,Except.bind,who.views,Calls.inside,ran]
  simp [require,Machine.ordinary,pure,Except.pure]

def branchAt (body : Raw.Block) (z : Spans) (done : Bool) (n : Nat) : Ctrl :=
  if done then cursor (leave z) 0 (.block ⟨code z,3⟩ :: rest body z) n else atPC body z 3 n

def flagged (s : Store) (done : Bool) := EchoReceive.put s 47 (bit done)

theorem conditional (base : Frame p f a) (live : Count p f s fd cap total)
    (body : Raw.Block) (z : Spans) (done : Bool)
    (slot : s.locals[47]? = some (bit done)) (paid : n+2 ≤ b.steps) :
    Listener.Positive.steps b p f (70::(if done then [] else [0]))
      (Mutex.movedTo a (cursor (code z) 2 (rest body z) (n+1)) s) =
    some (Mutex.movedTo a (branchAt body z done (n+2)) s) := by
  have cond : (code z)[2]? = some ⟨.If (.Copy 47) (leave z) [],70,z.branch⟩ := rfl
  rw [Count.branch base live cond slot (by omega)]
  cases done
  · exact Count.pop (inner := []) (k := 0) (body := code z) (i := 3) (tail := rest body z)
      (xs := []) base live rfl b (n+2)
  · rfl

theorem checked (base : Frame p f a) (src : Layout p f body z)
    (data : Count p f s fd cap total) (here : s.locals[46]? = some (EchoCounter.word x))
    (paid : n+2 ≤ b.steps) :
    let done := decide (x ≥ (total : Int))
    Listener.Positive.steps b p f (checkSites done) (Mutex.movedTo a (atPC body z 1 n) s) =
      some (Mutex.movedTo a (branchAt body z done (n+2)) (flagged s done)) := by
  let done := decide (x ≥ (total : Int))
  have right : s.locals[22]? = some (EchoCounter.word total) := data.count
  have computed : Raw.Full.compute s (.Binary .Ge (.Copy 46) (.Copy 22)) = .ok (bit done,s) := by
    have eval : Raw.Full.binary .Ge (EchoCounter.word x) (EchoCounter.word total) = .ok (bit done) := rfl
    simp only [Raw.Full.compute,must,_root_.Bind.bind,Except.bind,eval,
      EchoCounter.copied here (EchoCounter.wordLive _) (EchoCounter.wordFree _),
      EchoCounter.copied right (EchoCounter.wordLive _) (EchoCounter.wordFree _)]
    rfl
  have live : Count p f (flagged s done) fd cap total :=
    data.flag (by decide) (by decide) src.flag done
  have slot : (flagged s done).locals[47]? = some (bit done) :=
    (EchoCounter.installed (room data src.flag) (bitLive done)).2.1
  have cmp : (code z)[1]? = some
      ⟨.Let 47 (.Binary .Ge (.Copy 46) (.Copy 22)),69,z.compare⟩ := rfl
  have first := @Capacity.bind p f cap n 69 b a (code z) s (flagged s done) fd 1 (rest body z)
    z.compare (70::(if done then [] else [0])) 47 _ base live.toLocal cmp (by omega)
    (putStep base.caller (room data src.flag) computed (bitLive done))
  change Listener.Positive.steps b p f (checkSites done) (Mutex.movedTo a (cursor (code z) 1
    (rest body z) n) s) = some (Mutex.movedTo a (branchAt body z done (n+2)) (flagged s done))
  rw [show checkSites done = 69::70::(if done then [] else [0]) by cases done <;> rfl,first]
  change Listener.Positive.steps b p f (70::(if done then [] else [0]))
    (Mutex.movedTo a (cursor (code z) 2 (rest body z) (n+1)) (flagged s done)) = _
  exact conditional base live body z done slot paid

#print axioms putStep
#print axioms checked
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
