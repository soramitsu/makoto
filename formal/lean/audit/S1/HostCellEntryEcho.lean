import HostCellEntryGoals
import HostCellConstructorRun

/-! Use the released Echo constructor to exercise the generic entry.
    This establishes the handoff and publication prefix, independently
    of any choice of continuation after successful setup. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : HostLive.Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

open HostReserve.VC.Package.Echo.Parent
open Mutex (Chain)

def original (o : Heap.Oracle) := {HostReserve.VC.Package.Echo.Parent.request with oracle := o}

def inspect (bs : List UInt8) : Option (Schema.Program × Chain) := do
  let (p,s) ← Mutex.inspect bs
  guard (Echo.check p s)
  return (p,s)

variable {chain : Chain}

theorem handoff (ready : Mutex.Ready p chain) (checked : Echo.check p chain = true) (o : Heap.Oracle) :
    enter p (original o) = some chain.first.before := by
  obtain ⟨f,c,t,slot,start,frame,all⟩ := (Mutex.actual ready.first.read).state
  have stop := all o
  have site := stop.site
  simp only [atMutex,Bool.and_eq_true,beq_iff_eq] at site
  have time : chain.first.before.ctrl.ticks < root.budget.steps := by rw [site.1.1.2]; decide
  refine open_iff.mpr ⟨f,c,t,by change 0 < (3 : Nat); decide,slot,start,frame,⟨time,stop.fault,?_,?_⟩,stop.trace⟩
  · exact ⟨_,(Echo.checked ready checked).1⟩
  · intro i
    rw [stop.blank]

theorem exercised (ok : inspect bs = some (p,chain)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∀ o, enter p (original o) = some chain.first.before ∧
    ∀ rest, Mutex.Accept.Choices.Forced (Echo.run p o rest)
      chain.firstPool (if o 0 then 6 else 3) (Mutex.terminal chain o) := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,parsed,_,checked,rfl,rfl⟩ := ok
  simp only [Mutex.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at parsed
  obtain ⟨_,read,_,_,_,joined,rfl,rfl⟩ := parsed
  rw [EchoLock.decodeExact] at read
  have ready := Mutex.joined joined
  exact ⟨Raw.uniqueAt read,fun o => ⟨handoff ready checked o,Echo.forced ready checked o⟩⟩

#print axioms handoff
#print axioms exercised

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
