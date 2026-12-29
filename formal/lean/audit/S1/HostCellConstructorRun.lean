import HostCellConstructorEcho
import HostCellChoicesSetup

/-! Use the same constructor and publication rules for both Echo
    cells. The remaining two actions run the decoded option branches.
    Their success continuation is the original task pool. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Echo
open HostReserve.VC.Package.Echo.Parent
open Mutex (Start Chain Table)
open Mutex.Accept.Choices (Forced Solo initialOnly)

def choices (p : Schema.Program) (rest : Mutex.Machine) : Mutex.Machine where
  dispatch q :=
    if (q.aux 14).isSome then Mutex.choose p q .atomic else
    if (q.aux 9).isSome then Mutex.choose p q .mutex else rest.dispatch q
  wrap := rest.wrap

abbrev run (p : Schema.Program) (o : Heap.Oracle) (rest : Mutex.Machine) :=
  Constructor.machine p root.budget o (choices p rest)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}

theorem middle (s : Chain) (o : Heap.Oracle) : s.mid o = s.mid grant := by
  simp only [Mutex.Chain.mid,Mutex.Ticket.accepted,CellStep.installed,Mutex.Ticket.sent,
    Mutex.output,published,Node.mk.injEq]
  refine ⟨trivial,trivial,?_⟩
  funext i
  by_cases here : i = 9 <;> simp [setSlot,optionSlot,here]

theorem initial (h : Mutex.Ready p s) (ok : check p s = true)
    (o : Heap.Oracle) (rest : Mutex.Machine) :
    Pair p root.budget (run p o rest) s.firstPool 1 10 s.first.before (first s) mu o := by
  obtain ⟨made,wrapped,_⟩ := checked h ok
  have cells : Registry p s.firstPool := Tasks.Table.valid_empty _
  exact paired rfl cells (Mutex.actual h.first.read).separate made
    (by change wrapper p root.budget (registered p root.budget s.first.before (first s) 1) = _
        rw [installed h]; exact wrapped)
    rfl o (choices p rest)

theorem resumed (h : Mutex.Ready p s) (ok : check p s = true)
    (pass : o 0 = true) (rest : Mutex.Machine) :
    Pair p root.budget (run p o rest) (s.resumed o) 1 10 (s.mid o) (counter (s.mid o)) word o := by
  obtain ⟨_,_,_,new,pack,_⟩ := checked h ok
  have item := initial h ok o rest
  have cells : Registry p (s.resumed o) := by
    have prev : Registry p (second p root.budget s.first.before (first s) s.firstPool 1 10 mu o) :=
      item.first.valid
    rw [wraps h] at prev
    exact prev
  have made : make p root.budget (s.mid o) = some (counter (s.mid o)) := by
    rw [middle s o]
    exact new
  have ready : wrapper p root.budget (registered p root.budget (s.mid o) (counter (s.mid o))
      (s.resumed o).cells.next) = some word := by
    change wrapper p root.budget (registered _ _ _ _ 2) = _
    rw [atomic h,middle s o]
    exact pack
  exact paired rfl cells (h.mutex pass).2.1 made ready rfl o (choices p rest)

#print axioms middle
#print axioms initial
#print axioms resumed

variable {rest : Mutex.Machine} {start r : Table} {q : Start} {n : Nat}
    {d : Request} {x : Wrap}

theorem twoSteps (prior : Forced (run p o rest) start n (.running r))
    (only : Solo r q) (made : make p root.budget q = some d)
    (pack : wrapper p root.budget (registered p root.budget q d r.cells.next) = some x) :
    Forced (run p o rest) start (n+2) (.running (second p root.budget q d r 1 10 x o)) ∧
      Solo (second p root.budget q d r 1 10 x o)
        (result p root.budget (registered p root.budget q d r.cells.next) x o) := by
  let a := registered p root.budget q d r.cells.next
  have act : (run p o rest).dispatch q = .newCell d.cell (registered p root.budget q d) := by
    simp [run,machine,driver,made]
  have again : (run p o rest).dispatch a = .next (result p root.budget a x o) := by
    simp [run,machine,driver,a,exclusive (verified pack),fallback,pack]
  have live : Solo (update p root.budget q d r 1 10) a := only.resume _
  exact ⟨.step (.step prior (only.allocate act)) (live.go again),live.resume _⟩

theorem forced (h : Mutex.Ready p s) (ok : check p s = true)
    (o : Heap.Oracle) (rest : Mutex.Machine) :
    Forced (run p o rest) s.firstPool (if o 0 then 6 else 3) (Mutex.terminal s o) := by
  obtain ⟨_,_,no,_,_,last⟩ := checked h ok
  have a := initial h ok o rest
  obtain ⟨path,solo⟩ := twoSteps (rest := rest) (o := o) .start initialOnly a.parsed a.packed
  rw [wraps h] at path solo
  have live : Solo (s.first.pool o) (s.first.sent o) := ⟨rfl,solo.2⟩
  have clear : current (s.first.sent o) = none := no
  have empty : (s.first.sent o).aux 14 = none := by
    obtain ⟨_,_,_,_,_,_,all⟩ := (Mutex.actual h.first.read).state
    have before : s.first.change.after.aux 14 = none := by
      rw [(Mutex.made h.first.first).frame]
      exact congrFun (all grant).blank 14
    simp only [Mutex.Ticket.sent,Mutex.output,published,Mutex.created,setSlot,
      if_neg (show (14 : Nat) ≠ 9 by decide),if_neg (show (14 : Nat) ≠ 8 by decide),before]
  have hit : ((s.first.sent o).aux 9).isSome = true := rfl
  have phase : (run p o rest).dispatch (s.first.sent o) = Mutex.choose p (s.first.sent o) .mutex := by
    simp [run,machine,driver,make,clear,fallback,wrapper,choices,empty,hit]
  cases one : o 0 with
  | false =>
    simp only [Mutex.terminal,one,Bool.false_and,Bool.false_eq_true,ite_false]
    exact .step path (live.returns (by rw [phase];simp only [Mutex.choose,(h.early one).1]))
  | true =>
    have move : Forced (run p o rest) s.firstPool 3 (.running (s.resumed o)) :=
      .step path (live.go (by rw [phase];simp only [Mutex.choose,(h.mutex one).1]))
    have mid : Solo (s.resumed o) (s.mid o) := live.resume _
    have z := resumed h ok one rest
    obtain ⟨trace,again⟩ := twoSteps move mid z.parsed z.packed
    rw [stores h] at trace again
    have finalSolo : Solo (s.post o) (s.sent o) := ⟨rfl,again.2⟩
    have currentEq : current (s.sent o) = none := last
    have present : ((s.sent o).aux 14).isSome = true := rfl
    have yes : (run p o rest).dispatch (s.sent o) = Mutex.choose p (s.sent o) .atomic := by
      simp [run,machine,driver,make,currentEq,fallback,wrapper,choices,present]
    cases two : o 1 with
    | false =>
      simp only [Mutex.terminal,one,two,Bool.true_and,Bool.false_eq_true,ite_false,ite_true]
      exact .step trace (finalSolo.returns (by rw [yes];simp only [Mutex.choose,(h.fail one two).1]))
    | true =>
      simp only [Mutex.terminal,one,two,Bool.true_and,ite_true]
      exact .step trace (finalSolo.go (by rw [yes];simp only [Mutex.choose,(h.finish one two).1]))

#print axioms twoSteps
#print axioms forced

theorem fromBytes {bs : List UInt8} (parsed : Mutex.inspect bs = some (p,s))
    (ok : check p s = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Mutex.Checked p s ∧
    ∀ o rest, Forced (run p o rest) s.firstPool (if o 0 then 6 else 3) (Mutex.terminal s o) := by
  obtain ⟨unique,good⟩ := Mutex.certified parsed
  exact ⟨unique,good,forced good.prepared ok⟩

#print axioms fromBytes
end Echo
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
