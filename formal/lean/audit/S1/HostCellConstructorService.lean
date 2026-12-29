import HostCellConstructorHandoff
import HostCellDecisionBytes

/-! A path that still has a running pool at the eleventh action
    has reached the selected worker through the generic constructors.
    After setup, the existing choice analysis applies to that same
    pool and those same task identifiers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Echo
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Mutex (Start Chain Table)
open Mutex.Accept
open Mutex.Accept.Choices (Forced Chosen Service State)

variable {bs : List UInt8} {p : Schema.Program} {s : Chain} {o : Heap.Oracle}

theorem handoff (input : Decision.inspect bs = some (p,s)) (ok : check p s = true) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∃ launch z child, ∀ (service : Service) (o : Heap.Oracle) (path : Nat → Table) (ids : Nat → Nat),
      path 0 = s.firstPool →
      (∀ i, i < 11 → Chosen (stage p o service i) (path i) (ids i) (.running (path (i+1)))) →
      o 0 = true ∧ o 1 = true ∧ path 7 = incoming s o launch ∧
      ∃ g body sp w i, Goal.EchoStart.Worker p g body sp ∧
        Child.Dispatch p g body z root.budget cells 1 0 child w ∧
        7 ≤ i ∧ i < 11 ∧ ids i = 2 ∧ (path i).cells = (s.finished o).cells ∧
        (path i).tasks.read 2 = some (.live 14 w) ∧
        Tasks.Fire (Choices.machine p o service) (path i) 2 14 (service w) (.running (path (i+1))) := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,launch,z,child,_,_,_,proof,_⟩ := Decision.inspectSound input
  obtain ⟨_,read⟩ := proof.inspect
  obtain ⟨_,_,fn⟩ := proof.launchFn
  obtain ⟨_,no⟩ := proof.refused
  obtain ⟨_,yes⟩ := proof.granted
  have arrived := (Mutex.Accept.scheduled (o := grant) read fn rfl rfl).approach
  have valid := Mutex.joined arrived.joined
  refine ⟨same,launch,z,child,?_⟩
  intro service o path ids start steps
  obtain ⟨frames,selected,zero,old,after⟩ := splice valid ok start steps
  obtain ⟨one,two,h,g,body,sp,w,i,worker,entry,lo,hi,chosen,cellsEq,live,action⟩ :=
    Choices.program read fn no yes frames selected zero old
  rw [(after 7 (by decide)).1] at h
  rw [(after i (by omega)).2] at chosen
  rw [(after i (by omega)).1] at cellsEq live action
  rw [(after (i+1) (by omega)).1] at action
  exact ⟨one,two,h,g,body,sp,w,i,worker,entry,lo,hi,chosen,cellsEq,live,action⟩

#print axioms handoff
end Echo
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
