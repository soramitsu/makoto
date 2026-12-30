import HostMixedShallowControl

/-! Replay a verified prefix one frame below its original budget.
    The executable guard looks only for a step that took the last
    frame in the higher execution. It has no access to the scheduler.
    If that happened, the smaller execution returns a limit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace Shallow
open HostReserve.VC.Depth (boost)
variable {l t : HostBox.Memory obs} {a : HostBox.Change obs}
    {j : Constructor.Request} {rest : Driver obs}

def fits (p : Schema.Program) (f : Schema.Func) (b : Raw.Budget) (o : Heap.Oracle) :
    Nat → Raw.Config Raw.Window → HostBox.Memory obs → Bool
  | 0,_,_ => true
  | n+1,c,l =>
    match effectAt Raw.machine (engine obs o) p f l c.live.stack with
    | .error _ => false
    | .ok a =>
      room a.data != 0 && fits p f b o n (Raw.step Raw.machine p b a.advice c).state a.data

theorem smaller (ok : checked p = true) (depth : b.depth = u.depth+1)
    (path : Live Raw.machine (engine obs o) p f b k c l z t)
    (pos : room l ≠ 0) (sync : Calls.Synced u c (lower l).host.calls)
    (next : u.steps ≤ z.ticks → spent Raw.machine u z = true) :
    Runtime p req rest (Dispatch.eval p f u o n c (lower l)) ↔
    (k < n → z.ticks < u.steps → fits p f b o k c l = true →
      Runtime p req rest (Dispatch.eval p f u o (n-k) z (lower t))) := by
  induction path generalizing n with
  | here z mem =>
    constructor
    · exact fun h _ _ _ => h
    intro h
    cases n with
    | zero => rfl
    | succ n =>
      by_cases early : z.ticks < u.steps
      · exact h (Nat.zero_lt_succ n) early rfl
      rw [Dispatch.eval,if_pos (next (Nat.le_of_not_lt early))]
      rfl
  | @more k c z left right d go tail ih =>
    cases n with
    | zero => exact ⟨fun _ bad => by contradiction,fun _ => rfl⟩
    | succ n =>
      rw [Dispatch.eval]
      cases enough : spent Raw.machine u c with
      | true =>
        refine ⟨fun _ _ early => ?_,fun _ => rfl⟩
        have time := Nat.lt_of_le_of_lt
          (Nat.le_trans (Sequence.later _) (beforeEnd tail)) early
        unfold spent at enough
        split at enough <;> simp [Nat.not_le.mpr time] at enough
      | false =>
        have high : Go Raw.machine (engine obs o) p f b c (raised (lower left)) d := by
          rw [increase pos]
          exact go
        by_cases empty : room d.data = 0
        · rw [fits,go.1]
          rw [effect (facts ok).2.1, increase pos,go.1]
          simp [mixed,project,empty,Runtime]
        obtain ⟨hit,eq,aligned⟩ := projectStep ok sync depth enough high empty
        have shape : (engine obs o).shape p f (lower d.data) = true := go.2.1
        simp only [Bool.false_eq_true,ite_false,hit,reduceChange,shape,ite_true,eq,go.2.2.1,
          go.2.2.2,Reader.prior,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
        rw [fits,go.1]
        simp only [bne_iff_ne,ne_eq,Bool.and_eq_true,empty,not_false_eq_true,true_and]
        exact ih empty aligned next

#print axioms smaller
end Shallow
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
