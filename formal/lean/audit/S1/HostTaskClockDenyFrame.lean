import HostTaskClockBranches

/-! The initialized parent has exactly its two shared handles.
    Check the written destinations and transport the empty high
    slots through the actual publication and unwrap instructions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {x : Delivery} {u : Mutex.Start} {b : Raw.Budget} {n : Nat}

variable {frame after : Makoto.S1.Frame} {src dst site : Nat}
    {kind : Tasks.Kind} {w : Mutex.Start} {i : Nat} {c : Tasks.Cell Raw.Full.Value}

private theorem shifted (read : moveFrame frame site dst src = some after)
    (fromSlot : i ≠ src) (toSlot : i ≠ dst) : after i = frame i := by
  cases take : Makoto.S1.operand frame (.move src) with
  | none =>
    simp only [moveFrame,Makoto.S1.execute,Makoto.S1.eval,Makoto.S1.need,take] at read
    contradiction
  | some pair =>
    obtain ⟨v,u⟩ := pair
    have moved := (move_consumes take).2 i fromSlot
    have eq : some (setSlot u dst (some v)) = some after := by
      rw [← read]
      simp only [moveFrame,Makoto.S1.execute,Makoto.S1.eval,Makoto.S1.need,take]
      rfl
    cases eq
    exact (if_neg toSlot).trans moved

private theorem sameSlot (hi : 48 ≤ i) (ok : unwrap p b q kind = some (w,none)) : w.aux i = q.aux i := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,v,u,read,ok⟩ := ok
  split at ok
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,t,install,_,_,_,_,_,_,_,first,_,second,rfl,_⟩ := ok
    have low : optionSlot kind + 3 ≤ 17 := by cases kind <;> decide
    rw [Switch.install,if_neg (by simp [Switch.targets])] at install
    have original := (move_consumes read).2 i (by omega)
    have before := Switch.unbound (i := i) install (by simp [Switch.targets];omega)
    exact (shifted (i := i) second (by omega) (by omega)).trans
      ((shifted first (by omega) (by omega)).trans (before.trans original))
  simp only [Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,_,_,_,_,ok⟩ := ok
  cases kind <;> simp [Option.bind_eq_some_iff] at ok

def low (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) (id : Nat) : Bool := Id.run do
  let some d := make p b q | return false
  let some x := wrapper p b (registered p b q d id) | return false
  return decide (d.atSite.dst < 48 ∧ x.site.dst < 48)

private theorem across (ok : Clock.install p a q n kind = some (c,w))
    (fits : low p a.budget q n = true) (hi : 48 ≤ i) (blank : q.aux i = none) :
    w.aux i = none := by
  simp only [Clock.install,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,start,x,wrap,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i z pass
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,rfl,rfl⟩ := ok
  simp [low,start,wrap] at fits
  rw [sameSlot hi pass]
  simp [result,published,registered,setSlot,show i ≠ x.site.dst by omega,
    show i ≠ d.atSite.dst by omega,blank]

def small (p : Schema.Program) (a : HostBox.Request emptyObs) (s : Setup) : Bool :=
  low p (recap a 38).budget s.initial 1 && low p (recap a 38).budget s.middle 2 &&
  (List.range 48).all fun j => j == 12 || j == 17 || (s.parent.aux j).isNone

theorem Ready.fixed (h : Ready bs p a s) (size : small p a s = true) :
    s.parent.aux = Mutex.Accept.fixed := by
  simp only [small,Bool.and_eq_true] at size
  obtain ⟨_,_,_,opened⟩ := Dispatch.handoff.mp h.start
  funext j
  by_cases left : j = 12
  · subst j; exact h.held.1
  by_cases right : j = 17
  · subst j; exact h.held.2
  have absent : s.parent.aux j = none := by
    by_cases within : j < 48
    · simpa [left,right] using List.all_eq_true.mp size.2 j (List.mem_range.mpr within)
    have big := Nat.le_of_not_lt within
    exact across h.second size.1.2 big
      (across h.first size.1.1 big (opened.arrived.1.blank j))
  simp [absent,Mutex.Accept.fixed,EchoShared.install,setSlot,left,right,Mutex.prior]

theorem Prepared.fixedSlots (h : Prepared bs p a s worker x) (size : small p a s = true) :
    x.issued.aux = Mutex.Accept.fixed := by
  have clock := (h.ready.admission (n := 57) (by decide)).accepted
    (by rw [h.ready.cost];exact Nat.le_refl 57) worker
  have source := h.issue
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at source
  obtain ⟨_,_,_,_,_,_,made,_,_,_,eq,_⟩ := source
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,_,read,_,_,_,_,_,_,_,_,_,_,_,_,eq',_⟩ := made
  rw [← eq,← eq']
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨_,ran,_,_,_,_,rfl⟩ := read
  exact (visited ran).2.2.trans (clock.2.2.1.trans (h.ready.fixed size))

#print axioms Ready.fixed
#print axioms Prepared.fixedSlots
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
