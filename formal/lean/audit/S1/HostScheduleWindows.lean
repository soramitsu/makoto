import HostScheduleReplay
import HostMixedShutdownWindowsSource

/-! Use the very same Core bytes for the joint source proof and
    the cooperative task simulation. Read the entry from the
    program. No package name selects a function or a branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {left right : Ofuda.Header}

def root (p : Schema.Program) (n : Nat) : Option Nat := do
  let i ← p.entry
  guard (Registry.checks p n && Registry.defined p i)
  return i

def scheduled (bs xf : Bytes) (xs : List Bytes) (yf : Bytes) (ys : List Bytes)
    (depth budget slice n : Nat) :
    Option (Schema.Program × Packet × List Nat × Ofuda.Header × Ofuda.Header × Nat) := do
  let (p,t,ids,x,y) ← qualify bs xf xs yf ys depth budget slice
  return (p,t,ids,x,y,← root p n)

theorem entryChecked (read : inspect bs depth budget slice = some (p,t,ids))
    (entry : root p n = some fid) : p.entry = some fid ∧ Registry.check bs n fid = some p := by
  have dec := (Generated.Automatic.accepted.mp (inspected.mp read).1).1
  simp only [root,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at entry
  obtain ⟨_,index,_,ok,rfl⟩ := entry
  obtain ⟨scan,has⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨index,by simp [Registry.check,dec,scan,has,guard]⟩

theorem readScheduled
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid)) :
    qualify bs xf xs yf ys depth budget slice = some (p,t,ids,left,right) ∧
    root p n = some fid ∧ p.entry = some fid ∧ Registry.check bs n fid = some p := by
  simp only [scheduled,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,pass,_,entry,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  exact ⟨pass,entry,entryChecked (fromPair pass).1 entry⟩

theorem controls {C V : Type} [DecidableEq V]
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (cur : Raw.Cursor C) (b : Raw.Budget) (codes : Codes V) (seed : Seed)
    (answers : List (Network.Answer V)) :
    let z := Network.run cur p b codes (Network.initial cur p fid seed) answers
    p.entry = some fid ∧ Generated.AllGoals p t ∧
    (∀ policy floor, Certified bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker)))) ∧
    (Registry.Simulation.Supported z ↔ ∃ entry ds result,
       Raw.beginAt cur p fid = some entry ∧
       Tasks.Selection.Terminal.Replay (Registry.Simulation.model cur p b)
         (Tasks.initial 0 ⟨entry,none⟩) ds result ∧
       Registry.Simulation.Agrees z result ∧ (z.pool.stop = .live → ds.length = 2*answers.length)) := by
  obtain ⟨read,_,index,verified⟩ := readScheduled ok
  obtain ⟨inspectedCore,goals⟩ := fromPair read
  exact ⟨index,goals,(correct inspectedCore).2.2.2 goals,
    Registry.Simulation.selectors verified seed answers⟩

#print axioms entryChecked
#print axioms readScheduled
#print axioms controls
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
