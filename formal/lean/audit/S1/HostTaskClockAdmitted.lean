import HostTaskClockDenyRenew

/-! The admitted parent detaches task 2 and then copies the next
    socket. No worker turn is needed for this choice. Check the
    exact clock on both sides of the parent transition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {z : Delivery} {v : Mutex.Start} {minimum slice : Nat}

def admitted (p : Schema.Program) (z : Delivery) : Option Mutex.Start := do
  guard (plain z.parent)
  let some (some 2,t) := Again.release p z.parent | none
  let u ← Again.nextCopy p retry t
  guard (u.ctrl.ticks == 79 && decide (Cycle.atCopy u = some ⟨1,0,0⟩))
  return u

theorem Prepared.admitAt (h : Prepared bs p a s worker z)
    (ok : admitted p z = some v) (n : Nat) :
    (checkedMachine p (recap a n) worker).dispatch z.parent =
      if 79 ≤ n then .next v else .fault .limit := by
  simp only [admitted,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,clean,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i u sent
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨w,made,_,⟨stop,_⟩,rfl⟩ := ok
  have time := h.returned.1
  rw [continueAt clean (by omega) (by omega)]
  let small := (recap a n).budget
  have good := (Bool.and_eq_true_iff.mp clean).2
  have depth : small.depth = retry.depth := h.ready.depth
  have room : Post.longer.depth ≤ small.depth := by rw [depth];decide
  have atEnd : z.parent.ctrl.ticks = root.budget.steps := time
  have cost := (Again.releasePath (big := retry) ⟨by decide,by decide⟩ sent).2.2.1
  by_cases fits : Post.longer.steps ≤ small.steps
  · have paid : 66 ≤ n := fits
    have next := copyAt made depth (by rw [cost];decide) (by rw [cost];exact paid)
    rw [stop,show small.steps = n from rfl] at next
    by_cases yes : 79 ≤ n
    · rw [if_pos yes] at next ⊢
      have pass : Again.attempt p small z.parent = some (.next w) := by
        simp [Again.attempt,good,fits,room,atEnd,guard,sent,next]
      rw [pass]
      exact covered (by rw [time,stop];decide) (by rw [stop];exact yes)
    rw [if_neg yes] at next ⊢
    have pass : Again.attempt p small z.parent = none := by
      simp [Again.attempt,good,fits,room,atEnd,guard,sent,next]
    rw [pass]
    rfl
  have short : ¬ 66 ≤ n := fits
  have stop : Again.attempt p small z.parent = none := by simp [Again.attempt,fits,guard]
  rw [stop,if_neg (by omega)]
  rfl

theorem Prepared.newAdmit (h : Prepared bs p a s worker z) (ok : admitted p z = some v)
    (minimum slice : Nat) :
    (renew p a minimum slice worker).dispatch z.parent =
      if 79 ≤ minimum ∨ 15 ≤ slice then .next v else .fault .limit := by
  have paid : 79 ≤ allowedUntil minimum slice z.parent ↔ 79 ≤ minimum ∨ 15 ≤ slice := by
    rw [allowedUntil,h.returned.1];omega
  have move := h.admitAt ok (allowedUntil minimum slice z.parent)
  simp only [paid] at move
  exact move


#print axioms Prepared.admitAt
#print axioms Prepared.newAdmit
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
