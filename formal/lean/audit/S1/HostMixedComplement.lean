import HostMixedRenewals

/-! At an observed switch the alternate successor is fixed by the
    complement of the chosen bit. Check whether the real driver then
    returns without asking for another allocation. No worker may yet
    have been issued for this test to close the whole suffix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


def flipped (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (q : Mutex.Start) (w : Wrap) :=
  Constructor.result p b q w (fun j => !o j)

def finished (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (rest : Mutex.Machine) (q : Mutex.Start) (w : Wrap) : Bool :=
  let v := flipped p b o q w
  (current v).isNone && match rest.dispatch v with
    | .ret _ => true
    | _ => false

theorem flippedResult (diff : u q.data.next ≠ o q.data.next)
    (p : Schema.Program) (b : Raw.Budget) (w : Wrap) :
    Constructor.result p b q w u = flipped p b o q w := by
  have opposite : u q.data.next = !o q.data.next := by
    cases a : u q.data.next <;> cases h : o q.data.next <;> simp_all
  simp only [flipped,Constructor.result,published,opposite]

theorem returns (diff : u q.data.next ≠ o q.data.next)
    (done : finished p b o rest q w = true) :
    ∃ v, (machine p b u rest).dispatch (Constructor.result p b q w u) = .ret v := by
  simp only [finished,Bool.and_eq_true,Option.isNone_iff_eq_none] at done
  obtain ⟨empty,done⟩ := done
  rw [flippedResult diff]
  have mk : make p b (flipped p b o q w) = none := by simp [make,empty]
  have wr : wrapper p b (flipped p b o q w) = none := by simp [wrapper,empty]
  simp only [machine,driver,Constructor.fallback,mk,wr]
  split at done <;> try contradiction
  exact ⟨_,by assumption⟩

theorem closed {v : Mutex.Start} (prior : Common p b o u rest (Tasks.initial 10 v) (.running r))
    (live : r.tasks.read i = some (.live tag q)) (diff : u q.data.next ≠ o q.data.next)
    (size : r.tasks.next = 2) (done : finished p b o rest q w = true) (steps : Nat) :
    due (machine p b u rest) steps r i tag (Constructor.result p b q w u) := by
  obtain ⟨_,ret⟩ := returns diff done
  apply (resumed prior.both.2 live _ steps).mp
  apply (resumed prior.both.2 live _ 1).mpr
  simp [due,size,advance,ret,Duty]

#print axioms flippedResult
#print axioms returns
#print axioms closed
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
