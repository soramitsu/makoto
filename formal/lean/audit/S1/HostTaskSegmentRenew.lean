import HostMixedSoloOrigins

/-! A parent selection can have both spawn outcomes. Retain every
    continuing result and leave each terminal check to the caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

def grants : Mutex.Act → List Bool
  | .spawn .. => [false,true]
  | _ => [false]

theorem granted (origin : Origins p b m)
    (fire : Tasks.Fire m r i tag (m.dispatch q) (.running t)) :
    ∃ yes ∈ grants (m.dispatch q), Continuous.Signal.select p b m r i tag q yes = some t := by
  obtain ⟨yes,hit⟩ := recover origin fire
  unfold Continuous.Signal.select at hit ⊢
  generalize m.dispatch q = act at hit ⊢
  cases act <;> cases yes <;> first
    | exact ⟨false,by simp [grants],hit⟩
    | exact ⟨true,by simp [grants],hit⟩

def successors (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine) (t : Mutex.Table) :=
  match t.tasks.read 1 with
  | some (.live tag q) => (grants (m.dispatch q)).filterMap fun yes =>
      Continuous.Signal.select p b m t 1 tag q yes
  | _ => []

def ParentTurn (m : Mutex.Machine) (t r : Mutex.Table) :=
  ∃ tag q, t.tasks.read 1 = some (.live tag q) ∧
    Tasks.Fire m t 1 tag (m.dispatch q) (.running r)

theorem parentChosen (origin : Origins p b m) :
    r ∈ successors p b m t ↔ ParentTurn m t r := by
  constructor
  · intro seen
    unfold successors at seen
    split at seen <;> try contradiction
    rename_i tag q live
    obtain ⟨yes,_,found⟩ := List.mem_filterMap.mp seen
    exact ⟨tag,q,live,Continuous.Signal.selected origin found⟩
  rintro ⟨tag,q,live,fire⟩
  obtain ⟨yes,admitted,found⟩ := granted origin fire
  simp only [successors,live]
  exact List.mem_filterMap.mpr ⟨yes,admitted,found⟩

def SoundAt (m : Mutex.Machine) (t : Mutex.Table) :=
  (∃ z, Tasks.Step m (.running t) z) ∧
    ∀ why, ¬Tasks.Step m (.running t) (.fault why)

theorem renewAll {keep : Mutex.Table → Prop} (origin : Origins p b m) :
    Ready m keep t ↔ SoundAt m t ∧ ∀ r ∈ successors p b m t, keep r := by
  constructor
  · intro h
    refine ⟨⟨h.enabled,h.noFault⟩,?_⟩
    intro r hit
    obtain ⟨tag,q,live,fire⟩ := (parentChosen origin).mp hit
    exact h.renew tag q r live fire
  rintro ⟨⟨progress,ok⟩,next⟩
  exact ⟨progress,ok,fun tag q r live fire =>
    next r ((parentChosen origin).mpr ⟨tag,q,live,fire⟩)⟩


#print axioms granted
#print axioms parentChosen
#print axioms renewAll
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
