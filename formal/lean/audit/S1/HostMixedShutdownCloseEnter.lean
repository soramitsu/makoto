import HostMixedShutdownCloseCall

/-! Install the final wait loop and take its first true branch.
    These two ticks use no host or scheduler effects. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame} {flag : Bool}

namespace Shutdown.Close
open Listener.Positive (readyClose answerAt closedSlots waitSites active same reply Issued)
open Worker.Joint.Listener (save)
variable {limit : Listener.Positive.Limit} {block : Raw.Block} {g : Func} {t₀ : Mutex.Start}

theorem phase (base : Frame p f a) (live : Local p f s fd cap)
    (site : Raw.Full.place Raw.machine before.live.stack = i)
    (off : HostReserve.VC.atTop Raw.machine (Machine.marked p) before.live.stack = false)
    (plain : Mutex.independent p before.live.stack = true)
    (room : spent Raw.machine b before = false)
    (step : effectAt Raw.machine (Mutex.generic grant) p f (Mutex.movedTo a before s).data
      before.live.stack = .ok ⟨(Mutex.movedTo a before s).data,ad,none⟩)
    (go : (Raw.step Raw.machine p b ad before).status = .running)
    (next : (Raw.step Raw.machine p b ad before).state = after) :
    steps b p f (i::xs) (Mutex.movedTo a before s) =
      steps b p f xs (Mutex.movedTo a after s) := by
  let q := Mutex.movedTo a before s
  have ctrl : q.ctrl = before := rfl
  have shape : (Mutex.generic grant).shape p f q.data = true := (base.valid live before).1
  have clear : vacant q.data = true := (base.valid live before).2
  change effectAt Raw.machine (Mutex.generic grant) p f q.data before.live.stack =
    .ok ⟨q.data,ad,none⟩ at step
  change Listener.Positive.steps b p f (i::xs) q = _
  simp only [Listener.Positive.steps,runPathAt,ctrl,off,site,plain,room,step,shape,go,next,
    clear,beq_self_eq_true,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some,Option.isNone_none]
  rfl

def entry (body block : Raw.Block) (n : Nat) :=
  state n [.loop (waitLoop block) .top true,.block ⟨body,25⟩]

theorem installLoop (base : Frame p f a) (live : Local p f s fd cap)
    (pos : waiting body[24]? = some block) (paid : n < b.steps) :
    steps b p f (67::xs) (Mutex.movedTo a (Capacity.cursor body 24 [] n) s) =
      steps b p f xs (Mutex.movedTo a (entry body block (n+1)) s) := by
  unfold waiting at pos
  split at pos <;> try contradiction
  rename_i block bound loc seen
  cases pos
  refine Capacity.ordinary (mark := .loop) (ad := {}) (tail := []) (s := s)
    base live seen paid rfl rfl rfl ?_ ?_
  · simp only [EchoParent.action,Machine.perform,Machine.marked,Bool.false_eq_true,
      if_false,Machine.put,Calls.perform,base.caller.active,base.caller.fn,must,
      Bind.bind,Except.bind,base.caller.views,Calls.inside,Raw.Full.perform]
    rfl
  have fetch : Raw.machine.fetch ⟨body,24⟩ =
      some (⟨.While [] (.Const (.Bool true)) [] [] block bound,67,loc⟩,⟨body,25⟩) := by
    simp [Raw.machine,Raw.advance,seen]
  simp only [Raw.step,Capacity.cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega]
  rfl

theorem enter (base : Frame p f a) (live : Local p f s fd cap)
    (pos : waiting body[24]? = some block) (paid : n+2 ≤ b.steps) :
    steps b p f [67,67,0,67] (Mutex.movedTo a (Capacity.cursor body 24 [] n) s) =
      some (Mutex.movedTo a (pollAt body block (n+2)) s) := by
  let k : Raw.Spine Raw.Window := [.loop (waitLoop block) .head false,.block ⟨body,25⟩]
  let w := Capacity.cursor [] 0 k (n+2)
  let v := state (n+2) k
  have first : steps b p f [67,0,67] (Mutex.movedTo a (entry body block (n+1)) s) =
      steps b p f [0,67] (Mutex.movedTo a w s) := by
    refine phase (ad := {}) base live rfl rfl rfl ?_ rfl ?_ ?_
    · simp [spent,entry,state,show n+1 < b.steps by omega]
    all_goals
      simp only [Raw.step,entry,state,Raw.dispatch,Raw.phaseStep,
        show ¬n+1+1 > b.steps by omega,if_false]
      rfl
  have middle : steps b p f [0,67] (Mutex.movedTo a w s) =
      steps b p f [67] (Mutex.movedTo a v s) :=
    phase (ad := {}) base live rfl rfl rfl rfl rfl rfl rfl
  have last : steps b p f [67] (Mutex.movedTo a v s) =
      steps b p f [] (Mutex.movedTo a (pollAt body block (n+2)) s) :=
    phase (ad := {condition := true}) base live rfl rfl rfl rfl rfl rfl rfl
  exact (installLoop base live pos (by omega : n < b.steps)).trans
    (first.trans (middle.trans last))

#print axioms phase
#print axioms installLoop
#print axioms enter
end Shutdown.Close
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
