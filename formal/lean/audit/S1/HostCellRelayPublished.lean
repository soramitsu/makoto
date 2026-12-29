import HostCellRelayPath

/-! The first parent turn after publication runs the observed ordinary
    path. It takes the same branch and preserves the entire unread
    suffix at the two-handle copy. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor Constructor.Entry
open Constructor.Entry.Transcript (agrees unused later)
open HostReserve.VC.Package.Echo.Parent (emptyObs inputsAt grant root)
open Nested.After.Minimum
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {q t : Start} {rs : Race.Tape} {xs : List Nat}
variable {s : Mutex.Chain} {header launch z child w : Start} {o : Heap.Oracle}
    {tape : Race.Tape}

theorem skip (absent : atomic p b q 3 = none) (rs : Race.Tape) :
    atomic p b (later q rs) 3 = none := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨v,yes⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr bad)
  simp only [atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq] at yes
  obtain ⟨ctrl,go,_,free,x,y,read,_⟩ := yes
  have hit : (atomic p b q 3).isSome := by
    simp only [atomic,Option.isSome_iff_exists,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq]
    exact ⟨_,ctrl,go,(),free,x,y,read,rfl⟩
  rw [absent] at hit
  contradiction

theorem delegate (frame : q.aux = Mutex.Accept.fixed)
    (absent : atomic p root.budget q 3 = none) (rs : Race.Tape)
    (rest : Start → Mutex.Act) :
    (Mutex.combined p o rest).dispatch (later q rs) = rest (later q rs) := by
  have aux : (later q rs).aux = Mutex.Accept.fixed := frame
  have no : counterAct p root.budget o (later q rs) 3 = none := by
    unfold counterAct
    rw [aux]
    exact skip absent rs
  simp only [Mutex.combined,aux,no]
  rfl

theorem turn (input : Mutex.Accept.inspect p = some (s,header,launch,z,child))
    (slot : p.fns[10]? = some f)
    (agree : agrees rs (route p f (s.success grant) header)) :
    (Race.system p tape o).dispatch (later (s.success o) rs) =
      .next (later launch (unused rs (route p f (s.success grant) header))) := by
  simp only [Mutex.Accept.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,Bool.and_eq_true] at input
  obtain ⟨_,_,_,replay,_,⟨go,_⟩,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := input
  simp only [Mutex.Accept.verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.some.injEq,Option.pure_def,Prod.mk.injEq,Prod.exists] at replay
  obtain ⟨chain,joined,head,body,path,rfl,rfl,rfl⟩ := replay
  have ready := Mutex.joined joined
  have frame := (ready.first.complete grant chain.ctrl chain.next chain.yes).2
  obtain ⟨time,skip⟩ := Bool.and_eq_true_iff.mp go
  have actual := (legs (q := chain.success grant) slot path).2.2 rs agree
  rw [Mutex.Accept.same ready o]
  change Choices.route _ _ ((Mutex.combined p o (rest p (locateAt p o))).dispatch _) = _
  rw [delegate (q := chain.success grant) frame (Option.isNone_iff_eq_none.mp skip)]
  have ticks : ((later (chain.success grant) rs).ctrl.ticks == 38) = true := time
  simp [rest,actual,Choices.route,ticks]

#print axioms skip
#print axioms delegate
#print axioms turn
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Suffix
