import HostMixedShutdownPublicationVerdict

/-! Track the exact handoff node across a dispatcher prefix. Ordinary
    results must succeed or exhaust the requested budget. Keep the
    frame guard when the reader runs one frame below the trace. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace TracePrefix
open Mutex.Accept
variable {f g w : Func} {body : Raw.Block} {fd : Int}
    {n : Nat}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

def Covers (P : Mutex.Start → Prop) : Dispatch.Result emptyObs → Prop
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff v => P v

variable {P : Mutex.Start → Prop} {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {l t : HostBox.Memory emptyObs} {steps : Nat}

theorem prior (change : HostBox.Change emptyObs) (result : Dispatch.Result emptyObs) :
    Covers P (Dispatch.prior change result) ↔ Covers P result := by
  cases result with
  | ordinary answer => cases answer <;> exact Iff.rfl
  | handoff q => exact Iff.rfl

theorem cross (path : Live Raw.machine (engine emptyObs o) p f b steps c l z t)
    (depth : u.depth = b.depth)
    (next : u.steps ≤ z.ticks → spent Raw.machine u z = true) :
    Covers P (Dispatch.eval p f u o n c l) ↔
    (steps < n → z.ticks < u.steps → Covers P (Dispatch.eval p f u o (n-steps) z t)) := by
  induction path generalizing n with
  | here z mem =>
    constructor
    · exact fun h _ _ => h
    intro h
    cases n with
    | zero => rfl
    | succ n =>
      by_cases early : z.ticks < u.steps
      · exact h (Nat.zero_lt_succ n) early
      rw [Dispatch.eval,if_pos (next (Nat.le_of_not_lt early))]
      rfl
  | @more k c z left right d go tail ih =>
    cases n with
    | zero => exact ⟨fun _ bad => by contradiction,fun _ => rfl⟩
    | succ n =>
      rw [Dispatch.eval]
      cases room : spent Raw.machine u c with
      | true =>
        refine ⟨fun _ _ early => ?_,fun _ => rfl⟩
        have enough := Nat.lt_of_le_of_lt (Nat.le_trans (Sequence.later _) (beforeEnd tail)) early
        unfold spent at room
        split at room <;> simp [Nat.not_le.mpr enough] at room
      | false =>
        have eq : Raw.step Raw.machine p u d.advice c =
            Raw.step Raw.machine p b d.advice c := by
          rcases Nat.le_total u.steps b.steps with le|le
          · exact StepBudget.same le depth room
          · exact (StepBudget.same le depth.symm (unspent (.inl go.2.2.1))).symm
        obtain ⟨ran,shape,running,result⟩ := go
        simp only [Bool.false_eq_true,ite_false,ran,shape,ite_true,eq,running,result,prior,
          Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
        exact ih next

open Shallow

theorem crossLower (ok : Shallow.checked p = true) (depth : b.depth = u.depth+1)
    (path : Live Raw.machine (engine emptyObs o) p f b steps c l z t)
    (pos : room l ≠ 0) (sync : Calls.Synced u c (Shallow.lower l).host.calls)
    (next : u.steps ≤ z.ticks → spent Raw.machine u z = true) :
    Covers P (Dispatch.eval p f u o n c (Shallow.lower l)) ↔
    (steps < n → z.ticks < u.steps → Shallow.fits p f b o steps c l = true →
      Covers P (Dispatch.eval p f u o (n-steps) z (Shallow.lower t))) := by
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
        have time := Nat.lt_of_le_of_lt (Nat.le_trans (Sequence.later _) (beforeEnd tail)) early
        unfold spent at enough
        split at enough <;> simp [Nat.not_le.mpr time] at enough
      | false =>
        have high : Go Raw.machine (engine emptyObs o) p f b c (raised (Shallow.lower left)) d := by
          rw [increase pos]
          exact go
        by_cases empty : room d.data = 0
        · rw [Shallow.fits,go.1]
          rw [Shallow.effect (Shallow.facts ok).2.1, increase pos,go.1]
          simp [Shallow.mixed,Shallow.project,empty,Covers]
        obtain ⟨hit,eq,aligned⟩ := projectStep ok sync depth enough high empty
        have shape : (engine emptyObs o).shape p f (Shallow.lower d.data) = true := go.2.1
        simp only [Bool.false_eq_true,ite_false,hit,reduceChange,shape,ite_true,eq,go.2.2.1,
          go.2.2.2,prior,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
        rw [Shallow.fits,go.1]
        simp only [bne_iff_ne,ne_eq,Bool.and_eq_true,empty,not_false_eq_true,true_and]
        exact ih empty aligned next

#print axioms prior
#print axioms cross
#print axioms crossLower
end TracePrefix
end Reader.Limit.Decision
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
