import HostCellJoinedClear

/-! The time bound now includes the exact cost of the ordinary
    prefix. On return the drained table is computed at the preceding
    pool, including the case where only the first wrapper succeeded. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {s : Chain} {r : Table} {x : State} {n : Nat} {bs : List UInt8}
    {c : Ctrl} {m : World} {q : Start} {t : Store}

def timedVerify (bs : List UInt8) : Option (Schema.Program × Chain) := do
  let (p,s) ← verify bs
  guard (tight p 31)
  return (p,s)

structure Execution [Meaning] (p : Schema.Program) (s : Chain) (f : Func)
    (c : Ctrl) (t : Store) : Prop where
  contract : Main p f c t
  worker : Spawned p f c t
  bound : ∀ o tape, Finishes (Step p f o tape) (.jobs (Decision.verdict o)) 45 (entry f c t)
  cleanup : ∀ o tape, Retires p s o f tape (entry f c t)

theorem execution (accepted : timedVerify bs = some (p,s)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Ordinary model p ∧
      ∃ f c t, @Execution model p s f c t := by
  simp only [timedVerify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at accepted
  obtain ⟨_,_,ok,_,len,rfl,rfl⟩ := accepted
  obtain ⟨dec,_,positive,_⟩ := extract ok
  obtain ⟨unique,release,meaning,all⟩ := program ok
  refine ⟨unique,release,meaning,?_⟩
  intro model follows
  obtain ⟨ord,f,c,t,main,spawn⟩ := all model follows
  have first := fun o tape => timed (o := o) (tape := tape) dec len main.slot main.first main.frame
  refine ⟨ord,f,c,t,main,spawn,?_,fun o tape =>
    retires (assembled dec) (first o tape) (scheduled dec positive)⟩
  intro o tape
  refine relax ((first o tape).finish (scheduled dec positive)) ?_
  unfold turns
  split
  · decide
  · split <;> decide

#print axioms execution

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
