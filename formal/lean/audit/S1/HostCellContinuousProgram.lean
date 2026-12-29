import HostCellContinuousTable
import HostCellPostCountProgram

/-! Keep the worker's reached cursor and all inputs except the host
    tape and the explicitly chosen capacity for nested activations.
    Follow either launch order. The proof covers every accepted
    trace length, with no need to supply a lock result or caller PC. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After

def beginWorker (total : Raw.Budget) (w : Start) (tape : HostLive.Machine.Tape emptyObs) : Start :=
  let host := w.data.host
  let calls := {host.calls with room := total.depth - (w.ctrl.saved.length + 1)}
  {w with data := {w.data with host := {host with calls,tape}}}

variable {p : Schema.Program} {bs : List UInt8} {chain : Chain}

theorem fromBytes (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept, let r := resultPool (incoming chain grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      left.tasks.read 1 = some (.live 10 (Accept.back z (some 2))) ∧
      right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
      ∀ a, a = left ∨ a = right →
        Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running a) ∧
        a.tasks.read 2 = some (.live 14 w) ∧
        ∀ total tape n u, let start := beginWorker total w tape
          let active := a.resume 2 14 start
          applyAt p total n active 2 = some u →
          ∃ d, Applied p total n active u 2 14 start d ∧ d.node.aux = w.aux ∧
            u.tasks.read 1 = a.tasks.read 1 := by
  obtain ⟨same,launch,z,child,w,accept,l,r,both⟩ := PostCount.fromBytes inspected ok
  refine ⟨same,launch,z,child,w,accept,l,r,?_⟩
  intro a either
  obtain ⟨path,current,_⟩ := both a either
  refine ⟨path,current,?_⟩
  intro total tape n u start active ran
  obtain ⟨t,q,d,proof⟩ := applied ran
  have live : active.tasks.read 2 = some (.live 14 start) := rfl
  cases Option.some.inj (proof.live.symm.trans live)
  exact ⟨d,proof,proof.path.held,proof.tasks 1 (by decide)⟩

#print axioms fromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
