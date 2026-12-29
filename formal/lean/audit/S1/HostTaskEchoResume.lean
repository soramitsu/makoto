import HostTaskEchoAgain

/-! Supply the missing continuation at the checked parent cut.
    Other tasks retain the original dispatcher. A denial incurs a
    separate counter selection. A failed check cannot advance the
    task or invent a result. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

namespace Again

def sharedFrame (q : Start) : Bool :=
  let calls := q.data.host.calls
  let s := store q
  q.data.next == 2 && q.ctrl.live.fid == 10 && !q.ctrl.live.unlock && !q.ctrl.live.waited &&
    q.ctrl.saved.isEmpty && calls.live.fid == 10 && calls.saved.isEmpty &&
    calls.live.views.isEmpty && calls.live.back.isEmpty && vacant q.data &&
    s.locals.length == 50 && [31,32,33,34,35,36,37,38,39].all (fun i =>
      s.locals[i]? == some Raw.Full.empty) &&
    (List.range s.locals.length).all (fun i =>
      i == 12 || i == 17 || i == 37 || i == 38 || (q.aux i).isNone) &&
    match q.aux 12,q.aux 17,Relay.Entry.Socket.descriptor q with
    | some (.shared (.mutex 1)),some (.shared (.atomic 2)),some x =>
      decide (0 < x) && Raw.Data.inRange .I64 x && s.locals[26]? == some (number x .I64)
    | _,_,_ => false

def handles (q : Start) : Bool :=
  sharedFrame q && poll q 1 &&
    match selection q with
    | some j =>
      if q.ctrl.ticks == root.budget.steps then
        q.data.host.world.history.length == 4 &&
          Post.here q.ctrl.live.stack == some (Post.nextSite j)
      else q.ctrl.ticks == 69 && q.data.host.world.history.length == 5
    | _ => false

def counted (q : Start) : Bool :=
  match selection q,(store q).locals[42]? with
  | some none,some (Raw.Full.Value.node (.number x .U64) []) => Raw.Data.inRange .U64 x && atPC q == 64
  | _,_ => false

def attempt (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Mutex.Act := do
  guard (handles q && decide (Post.longer.steps ≤ b.steps ∧ Post.longer.depth ≤ b.depth))
  if q.ctrl.ticks == root.budget.steps then
    let (j,u) ← release p q
    match j with
    | some _ => return .next (← nextCopy p b u)
    | none =>
      let d ← increment p b u
      return .atomic 2 3 (EchoCounter.op .failed d.resume)
  else
    guard (counted q)
    return .next (← nextCopy p b q)

def resume (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) (q : Start) : Mutex.Act :=
  match Relay.Entry.Socket.action p o worker q with
  | .fault .limit => (attempt p b q).getD (.fault .limit)
  | other => other

def system (p : Schema.Program) (o : Heap.Oracle) (b worker : Raw.Budget) : Mutex.Machine :=
  {Relay.Entry.Socket.system p o worker with dispatch := resume p o b worker}

variable {worker : Raw.Budget} {a : Mutex.Act}

theorem same (ordinary : Relay.Entry.Socket.action p o worker q ≠ .fault .limit) :
    (system p o b worker).dispatch q = Relay.Entry.Socket.action p o worker q := by
  simp only [system,resume]

theorem exactStep (ok : attempt p b q = some a)
    (cut : Relay.Entry.Socket.action p o worker q = .fault .limit) :
    (system p o b worker).dispatch q = a := by
  simp [system,resume,cut,ok]

theorem retained (no : attempt p b q = none) :
    (system p o b worker).dispatch q = Relay.Entry.Socket.action p o worker q := by
  by_cases cut : Relay.Entry.Socket.action p o worker q = .fault .limit
  · simp [system,resume,cut,no]
  exact same cut

theorem nextPassage (ok : nextCopy p b q = some u) : Passage p b q.ctrl u.ctrl := by
  obtain ⟨_,ne,path⟩ := nextIff.mp ok
  exact (path.path ne).passage ne

theorem progress (ok : attempt p b q = some a) : OnReplies p b m q a := by
  simp only [attempt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨_,steps,depth⟩,ok⟩ := ok
  split at ok
  · simp only [Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,u,ready,ok⟩ := ok
    have path := (releasePath (big := b) ⟨steps,depth⟩ ready).1
    cases j with
    | none =>
      obtain ⟨d,add,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      intro v
      exact path.join (due add).progress
    | some i =>
      obtain ⟨w,step,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact path.join (nextPassage step)
  · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,_,moved,rfl⟩ := ok
    exact nextPassage moved

#print axioms same
#print axioms exactStep
#print axioms retained
#print axioms nextPassage
#print axioms progress
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
