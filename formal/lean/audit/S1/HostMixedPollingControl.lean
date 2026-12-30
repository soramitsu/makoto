import HostMixedCapacityUncapped

/-! A loop head with a constant true condition spends one
    tick for entry, then two free transitions. This works both
    before the first accept and after any number of retries. -/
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

def state (n : Nat) (stack : Raw.Spine Raw.Window) : Raw.Config Raw.Window :=
  ⟨⟨10,stack,false,false⟩,[],n⟩

def loopAt (body : Raw.Block) (l : Raw.Loop) (first : Bool) (n : Nat) :=
  state n [.loop l .top first,.block ⟨body,22⟩]

def spine (body : Raw.Block) (l : Raw.Loop) : Raw.Spine Raw.Window :=
  [.loop l .body false,.block ⟨body,22⟩]

theorem quiet (base : Frame p f a) (live : Local p f s fd cap)
    (site : Raw.Full.place Raw.machine before.live.stack = i)
    (off : HostReserve.VC.atTop Raw.machine (Machine.marked p) before.live.stack = false)
    (plain : Mutex.independent p before.live.stack = true)
    (room : spent Raw.machine b before = false)
    (step : effectAt Raw.machine (Mutex.generic grant) p f (Mutex.movedTo a before s).data
      before.live.stack = .ok ⟨(Mutex.movedTo a before s).data,ad,none⟩)
    (go : (Raw.step Raw.machine p b ad before).status = .running)
    (next : (Raw.step Raw.machine p b ad before).state = after)
    (more : stop (Mutex.movedTo a after s) = false) :
    Lead p b f [i] (Mutex.movedTo a before s) (Mutex.movedTo a after s) := by
  have silent : Listener.Positive.steps b p f [i] (Mutex.movedTo a before s) =
      some (Mutex.movedTo a after s) := by
    let q := Mutex.movedTo a before s
    have ctrl : q.ctrl = before := rfl
    have shape : (Mutex.generic grant).shape p f q.data = true := (base.valid live before).1
    have clear : vacant q.data = true := (base.valid live before).2
    change effectAt Raw.machine (Mutex.generic grant) p f q.data before.live.stack =
      .ok ⟨q.data,ad,none⟩ at step
    change Listener.Positive.steps b p f [i] q = _
    simp only [Listener.Positive.steps,runPathAt,ctrl,off,site,plain,room,step,shape,go,next,
      clear,beq_self_eq_true,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
      Option.pure_def,Option.bind_some,Option.isNone_none]
    rfl
  obtain ⟨_,silent,v,step,finish⟩ := silentStep silent
  cases finish
  exact Listener.Configured.Discovery.one step silent (by assumption)

theorem silentPrefix {i : Nat} {q v : Mutex.Start}
    (first : Lead p b f [i] q v)
    (off : HostReserve.VC.atTop Raw.machine (Machine.marked p) q.ctrl.live.stack = false)
    (xs : List Nat) :
    Listener.Positive.steps b p f (i::xs) q = Listener.Positive.steps b p f xs v := by
  have hit : runPathAt b p f [i] q = some v := first.replay []
  simp only [Listener.Positive.steps,off,hit,Bool.not_false,guard,if_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem beginSteps (base : Frame p f a) (live : Local p f s fd cap)
    (loop : Raw.Retry.listener body = some l)
    (paid : n < b.steps) (fresh : Bool)
    (ordinary : sharedCopy (Mutex.movedTo a (cursor l.body 0 (spine body l) (n+1)) s) = false) :
    Lead p b f [32,0,32] (Mutex.movedTo a (loopAt body l fresh n) s)
      (Mutex.movedTo a (cursor l.body 0 (spine body l) (n+1)) s) ∧
    ∀ xs, Listener.Positive.steps b p f (32::0::32::xs) (Mutex.movedTo a (loopAt body l fresh n) s) =
      Listener.Positive.steps b p f xs (Mutex.movedTo a (cursor l.body 0 (spine body l) (n+1)) s) := by
  unfold Raw.Retry.listener at loop
  split at loop <;> try contradiction
  rename_i block limit loc seen
  cases loop
  let l : Raw.Loop := ⟨32,[],.Const (.Bool true),[],[],block⟩
  let k : Raw.Spine Raw.Window := [.loop l .head false,.block ⟨body,22⟩]
  let w := cursor [] 0 k (n+1)
  let v := state (n+1) k
  have first : Lead p b f [32] (Mutex.movedTo a (loopAt body l fresh n) s)
      (Mutex.movedTo a w s) := by
    refine quiet (ad := {}) base live rfl rfl rfl ?_ rfl ?_ ?_ rfl
    · simp [spent,loopAt,state,paid]
    all_goals
      simp only [Raw.step,loopAt,state,Raw.dispatch,Raw.phaseStep,
        show ¬n+1 > b.steps by omega,if_false]
      rfl
  have middle : Lead p b f [0] (Mutex.movedTo a w s) (Mutex.movedTo a v s) :=
    quiet (ad := {}) base live rfl rfl rfl rfl rfl rfl rfl rfl
  have last : Lead p b f [32] (Mutex.movedTo a v s)
      (Mutex.movedTo a (cursor block 0 (spine body l) (n+1)) s) := by
    refine quiet (ad := {condition := true}) base live rfl rfl rfl rfl ?_ rfl rfl ?_
    · rfl
    · exact ordinary
  refine ⟨first.append (middle.append last),fun xs => ?_⟩
  exact (silentPrefix first rfl _).trans
    ((silentPrefix middle rfl _).trans (silentPrefix last rfl xs))

theorem beginLoop (base : Frame p f a) (live : Local p f s fd cap)
    (loop : Raw.Retry.listener body = some l)
    (paid : n < b.steps) (fresh : Bool)
    (ordinary : sharedCopy (Mutex.movedTo a (cursor l.body 0 (spine body l) (n+1)) s) = false) :
    Lead p b f [32,0,32] (Mutex.movedTo a (loopAt body l fresh n) s)
      (Mutex.movedTo a (cursor l.body 0 (spine body l) (n+1)) s) :=
  (beginSteps base live loop paid fresh ordinary).1

#print axioms silentPrefix
#print axioms beginSteps
#print axioms quiet
#print axioms beginLoop
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
