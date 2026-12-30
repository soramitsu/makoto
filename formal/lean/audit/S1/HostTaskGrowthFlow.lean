import HostTaskGrowthAccept
import HostTaskCoverageExcluded

/-! Start from the released entry and replay the common nine
    selections once. Both schedulers reach the same pool. Only the
    earlier residual driver is exhausted on the selected parent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant inputsAt)
open Coverage (replayed)
open Coverage.EchoLimit (fixedInput turns)
variable {yes allow : Bool} {q v : Mutex.Start} {r t : Mutex.Table}


def baseline (p : Schema.Program) :=
  Echo.choices p (connected p (Relay.Entry.Socket.system p grant root.budget))

def increased (p : Schema.Program) (b : Raw.Budget) :=
  Echo.choices p (connected p (Again.extended p grant b root.budget))

theorem containsPath (p : Schema.Program) (b : Raw.Budget) :
    Extends (baseline p) (increased p b) :=
  options p (attach p ((parent p grant b root.budget).chain (second p grant b root.budget)))

def allowance : Raw.Budget := {root.budget with steps := 88}

def input : HostBox.Request emptyObs :=
  {fixedInput with budget := allowance, tape := fun i site =>
    if i < 3 then fixedInput.tape i site else inputsAt (77 + 11*(i-3)) 3 site}

abbrev prior (p : Schema.Program) := machine p allowance grant (baseline p)
abbrev current (p : Schema.Program) := machine p allowance grant (increased p allowance)

def common (p : Schema.Program) (q : Mutex.Start) (yes : Bool) : Option Mutex.Table := do
  let some (.running r) := Coverage.execute (prior p) (Tasks.initial 10 q) (turns yes) | none
  let some (.live 10 v) := r.tasks.read 1 | none
  guard (v.ctrl.ticks == 64 && spent Raw.machine root.budget v.ctrl &&
    !spent Raw.machine allowance v.ctrl)
  let .fault .limit := (prior p).dispatch v | none
  return r

structure Shared (p : Schema.Program) (q : Mutex.Start) (r : Mutex.Table) : Prop where
  short : Tasks.Reachable (prior p) (Tasks.initial 10 q) (.running r)
  long : Tasks.Reachable (current p) (Tasks.initial 10 q) (.running r)
  cut : ∃ v, r.tasks.read 1 = some (.live 10 v) ∧ v.ctrl.ticks = 64 ∧
    spent Raw.machine root.budget v.ctrl = true ∧ spent Raw.machine allowance v.ctrl = false ∧
    (prior p).dispatch v = .fault .limit

theorem shared (hit : common p q yes = some r) : Shared p q r := by
  unfold common at hit
  split at hit <;> try contradiction
  rename_i u ran
  split at hit <;> try contradiction
  rename_i w live
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,
    beq_iff_eq] at hit
  obtain ⟨_,⟨⟨time,short⟩,more⟩,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i stop
  cases hit
  have path := replayed ran .refl
  have change : Extends (prior p) (current p) := (containsPath p allowance).through _ _ _
  exact ⟨path,change.path path (by simp),w,live,time,short,by simpa using more,stop⟩


#print axioms containsPath
#print axioms shared
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
