import HostCellJoinedRelease
import HostCellJoinedStart

/-! Nonvacuity of the scheduled execution. At least one run of the
    same machine reaches the worker from the ordinary source entry
    with the checked closure and its two captured references. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Worker.Joint.Single (cells)
open HostReserve.VC.Package.Echo

variable {p : Schema.Program} {bs : List UInt8} {s : Chain}

def Spawned (p : Schema.Program) (f : Func) (c : Ctrl) (t : Store) :=
  ∀ tape, ∃ n r z child w g b sp,
    Path (Step p f grant tape) (entry f c t) n (.jobs (.running r)) ∧
    r.tasks.read 2 = some (.live 14 w) ∧ EchoStart.Worker p g b sp ∧
    Child.Dispatch p g b (Positive.withTape z tape) root.budget cells 1 0
      (Positive.withTape child tape) (Positive.withTape w tape)

theorem program (ok : verify bs = some (p,s)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧
    (∃ model, Follows p model) ∧
    ∀ model, Follows p model → @Ordinary model p ∧
      ∃ f c t, @Main model p f c t ∧ Spawned p f c t := by
  obtain ⟨same,questions,spawn,model,body⟩ := release ok
  refine ⟨same,questions,model,?_⟩
  intro m law
  obtain ⟨ordinary,f,c,t,h⟩ := body m law
  refine ⟨ordinary,f,c,t,h,?_⟩
  intro tape
  obtain ⟨r,z,child,w,g,b,sp,path,active,worker,d⟩ := spawn tape
  obtain ⟨_,_,init⟩ := starts (o := grant) (tape := tape) (extract ok).1 h.slot h.first h.frame
  obtain ⟨_,run⟩ := scheduledPath init path
  exact ⟨_,r,z,child,w,g,b,sp,run,active,worker,d⟩

#print axioms program

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
