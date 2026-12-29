import HostCellEntryPairs

/-! Transferring both optional handles does not inspect the next host
    reply. Denial returns the byte 2. Two grants leave exactly the
    original cell table and the new input on the only live task. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript
variable {rs : Machine.Tape obs} {r : Report obs}

open HostReserve.VC.Package.Echo.Parent (emptyObs root inputsAt)
open Mutex.Accept
open Mutex.Accept.Nested.After.Minimum

variable {chain : Mutex.Chain} {x : Report emptyObs} {replies : Race.Tape}
    {m : Mutex.Machine} {tape : Race.Tape}

open Mutex.Accept.Choices (Forced Solo)
variable {w v : Mutex.Start} {d : Request} {wrap : Wrap} {pool : Mutex.Table}
    {kind : Tasks.Kind} {value : Option Raw.Full.Value}

def OutcomeAt (p : Schema.Program) (chain : Mutex.Chain) (o : Heap.Oracle)
    (m : Mutex.Machine) (rs : Race.Tape) : Prop :=
  let sys := Echo.run p o m
  let source := init chain rs
  if o 0 && o 1 then
    ∃ r, Forced sys source 6 (.running r) ∧ Solo r (later (chain.success o) rs) ∧
      r.cells = (chain.finished o).cells ∧ r.tasks.next = 2
  else Forced sys source (if o 0 then 6 else 3) (.exit (number 2 .U8))

theorem mutexAct (h : Mutex.Ready p chain) (ok : Echo.check p chain = true)
    (o : Heap.Oracle) (m : Mutex.Machine) (rs : Race.Tape) :
    (Echo.run p o m).dispatch (later (chain.first.sent o) rs) =
      Mutex.choose p (later (chain.first.sent o) rs) .mutex := by
  have clear : current (later (chain.first.sent o) rs) = none := (Echo.checked h ok).2.2.1
  have empty : (later (chain.first.sent o) rs).aux 14 = none := by
    obtain ⟨_,_,_,_,_,_,all⟩ := (Mutex.actual h.first.read).state
    have before : chain.first.change.after.aux 14 = none := by
      rw [(Mutex.made h.first.first).frame]
      exact congrFun (all HostReserve.VC.Package.Echo.Parent.grant).blank 14
    simp only [later,Mutex.Ticket.sent,Mutex.output,published,Mutex.created,setSlot,
      if_neg (show (14 : Nat) ≠ 9 by decide),if_neg (show (14 : Nat) ≠ 8 by decide),before]
  have hit : ((later (chain.first.sent o) rs).aux 9).isSome = true := rfl
  simp [Echo.run,machine,driver,make,clear,fallback,wrapper,Echo.choices,empty,hit]

theorem atomicAct (h : Mutex.Ready p chain) (ok : Echo.check p chain = true)
    (o : Heap.Oracle) (m : Mutex.Machine) (rs : Race.Tape) :
    (Echo.run p o m).dispatch (later (chain.sent o) rs) =
      Mutex.choose p (later (chain.sent o) rs) .atomic := by
  obtain ⟨_,_,_,_,_,last⟩ := Echo.checked h ok
  have clear : current (later (chain.sent o) rs) = none := last
  have present : ((later (chain.sent o) rs).aux 14).isSome = true := rfl
  simp [Echo.run,machine,driver,make,clear,fallback,wrapper,Echo.choices,present]

theorem chosen (h : Mutex.Ready p chain) (ok : Echo.check p chain = true)
    (o : Heap.Oracle) (m : Mutex.Machine) (rs : Race.Tape) :
    OutcomeAt p chain o m rs := by
  obtain ⟨r,path,solo,cells,id⟩ := firstPair h ok o m rs
  simp only [OutcomeAt]
  cases one : o 0 with
  | false =>
    simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    exact .step path (solo.returns (by
      rw [mutexAct h ok];simp only [Mutex.choose,unwrapLater (h.early one).1]))
  | true =>
    have step : Forced (Echo.run p o m) (init chain rs) 3
        (.running (r.resume 1 10 (later (chain.mid o) rs))) :=
      .step path (solo.go (by
        rw [mutexAct h ok];simp only [Mutex.choose,unwrapLater (h.mutex one).1]))
    obtain ⟨a,trace,only,seen,stable⟩ := secondPair h ok one step (solo.resume _) cells
    cases two : o 1 with
    | false =>
      simp only [Bool.true_and,Bool.false_eq_true,ite_false,ite_true]
      exact .step trace (only.returns (by
        rw [atomicAct h ok];simp only [Mutex.choose,unwrapLater (h.fail one two).1]))
    | true =>
      simp only [Bool.true_and,ite_true]
      exact ⟨_,.step trace (only.go (by
        rw [atomicAct h ok];simp only [Mutex.choose,unwrapLater (h.finish one two).1])),
        only.resume _,seen,stable.trans id⟩

#print axioms mutexAct
#print axioms atomicAct
#print axioms chosen
end Transcript
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
