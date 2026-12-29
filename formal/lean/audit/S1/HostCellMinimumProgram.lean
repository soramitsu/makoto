import HostCellMinimumCut
import HostCellPostCountProgram

/-! Complete-line inputs cannot get past the count update on the
    release clock, in either reviewed worker order. This conclusion
    is independent of all later continuations after a paid update. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Positive (prefixBytes)

def verified (p : Schema.Program) : Bool := Nested.check p && costs p && guardCost p

def Stops (p : Schema.Program) (serve : Positive.Parser) :=
  ∀ s, After.action p s = .fault .limit → serve s = .fault .limit

theorem afterStops (p : Schema.Program) : Stops p (After.action p) := fun _ => id

theorem recordStops (p : Schema.Program) : Stops p (PostCount.action p) := by
  intro s cut
  rw [PostCount.action,cut]

def Second (p : Schema.Program) (serve : Positive.Parser) (parent child w : Start) (a : Table) : Prop :=
  ∀ tape : HostLive.Machine.Tape emptyObs, let worker := Positive.withTape w tape
    let r := a.resume 2 14 worker
    0 < (WorkerTurn.first worker).status → 10 ∈ prefixBytes worker →
    ∃ f body sender inner t q,
      Child.Dispatch p f body (Positive.withTape parent tape) root.budget cells 1 0
        (Positive.withTape child tape) worker ∧
      Positive.Read worker t ∧
      let u := r.resume 2 14 (WorkerTurn.opened worker body t)
      Decision.Response p body worker r u ∧
      (∀ d, Tasks.Selection.select (Complete.machine p serve) r 2 d = some u) ∧
      (∀ out, Choices.Chosen (Complete.machine p serve) u 2 out ↔ out = .fault .limit) ∧
      (∀ d, Tasks.Selection.select (Complete.machine p serve) u 2 d = none) ∧
      (Complete.Limited p f worker body inner t q ∨
        ∃ suspended, Complete.SentTo p f sender worker body inner t q suspended ∧
          Delivered p sender body inner worker t q suspended ∧ End p suspended)

variable {bs : List UInt8} {p : Schema.Program} {chain : Chain} {serve : Positive.Parser}

theorem fromBytes (inspected : Decision.inspect bs = some (p,chain)) (ok : verified p = true)
    (stop : Stops p serve) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept, let r := resultPool (incoming chain grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      left.tasks.read 1 = some (.live 10 (back z (some 2))) ∧
      right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
      ∀ a, a = left ∨ a = right →
        Tasks.Reachable (Complete.machine p serve) (.running chain.firstPool) (.running a) ∧
        a.tasks.read 2 = some (.live 14 w) ∧ Second p serve z child w a := by
  simp only [verified,Bool.and_eq_true] at ok
  obtain ⟨⟨ok,basic⟩,guarded⟩ := ok
  obtain ⟨localOK,parse,_⟩ := Complete.verified inspected (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨same,launch,z,child,w,accept,h⟩ :=
    Complete.fromBytes inspected parse localOK serve
  exact ⟨same,launch,z,child,w,accept,h.1,h.2.1,fun a order => by
    obtain ⟨path,slot,both⟩ := h.2.2 a order
    refine ⟨path,slot,?_⟩
    intro tape worker r pos hit
    obtain ⟨f,body,_,sender,inner,_,t,q,dispatch,read,entry,response,_,select,next⟩ := both tape pos hit
    refine ⟨f,body,sender,inner,t,q,dispatch,read,response,select,?_⟩
    rcases next with ⟨cut,fire,pick⟩|⟨s,call,fire,pick⟩
    · exact ⟨fire,pick,.inl cut⟩
    · have done := delivered inspected ok dispatch read call
      have halt := cutoff basic guarded entry hit call (continued inspected ok call done)
      have fault := stop s halt.1
      refine ⟨fun out => ?_,fun d => ?_,.inr ⟨s,call,done,halt⟩⟩
      · rw [fire,fault]
        constructor
        · intro fired; cases fired; rfl
        · rintro rfl; exact .fault
      · rw [pick,fault]; rfl⟩

#print axioms afterStops
#print axioms recordStops
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
