import HostTaskClockSuffix
import HostMixedCertificate
import HostTaskRoundClockBridge

/-! Factor out all step allowances at the reviewed listener,
    including the strict post-publication duties. Every other oracle,
    tape, input, fuel and depth remains in the package claim. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Transcript.Startup (Awake)
open HostReserve.VC (actual)
variable {drivers : Drivers}

def requestAt (n : Nat) := {input with budget := {input.budget with steps := n}}

inductive Chosen : ∀ (obs : Machine.Obs), HostReserve.VC.Input →
    Machine.Tape obs → Heap.Oracle → Prop where
  | listener (n : Nat) : Chosen emptyObs (requestAt n) EchoLimit.fixedInput.tape grant

def Outside (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ m, Raw.Full.Goal.Follows p m → ∀ f, p.fns[10]? = some f →
    ∀ a, Awake a → ∀ obs tape o, ¬ Chosen obs a tape o →
      let req := actual a o tape
      @Coverage.Result obs m p req f (drivers obs a) true (Dispatch.read bs req)

def Listener (p : Schema.Program) (q : Mutex.Start) (d : Request) (x : Wrap)
    (drivers : Drivers) : Prop :=
  ∀ n, suffix p q d x n (drivers emptyObs (requestAt n))

theorem Cut.listener (h : Cut bs p q d)
    (packed : wrapper p (extraTick input.budget) (after p q d) = some x)
    (seen : Transcript.echo bs = some p)
    (cert : Transcript.Certified bs p drivers) :
    Listener p q d x drivers := by
  obtain ⟨m,eqs⟩ := cert.2.1
  letI : Meaning := m
  have shape := (Transcript.checked seen).2.2
  obtain ⟨f,_,slot,_⟩ := h.function
  obtain ⟨_,_,_,out,_⟩ := Transcript.shape shape slot
  have all := Transcript.Startup.requests shape (cert.2.2 m eqs).2
  intro n
  by_cases tiny : n ≤ 28
  · simp only [suffix,if_pos tiny]
  have active : Awake (requestAt n) :=
    ⟨rfl,rfl,show 1 < 3 from by decide,show 1 < n from by omega,show 1 < 64 from by decide⟩
  apply (h.resultIff packed slot out n _).mp
  exact all f slot (requestAt n) active emptyObs EchoLimit.fixedInput.tape grant

theorem Cut.split (h : Cut bs p q d)
    (packed : wrapper p (extraTick input.budget) (after p q d) = some x)
    (seen : Transcript.echo bs = some p) (ready : Transcript.Startup.check p = true) :
    Transcript.Certified bs p drivers ↔ Listener p q d x drivers ∧ Outside bs p drivers := by
  have shape := (Transcript.checked seen).2.2
  constructor
  · intro cert
    refine ⟨h.listener packed seen cert,?_⟩
    intro m eqs f slot a active obs tape o _
    exact Transcript.Startup.requests shape (cert.2.2 m eqs).2 f slot a active obs tape o
  · rintro ⟨here,other⟩
    apply Transcript.Startup.sufficient seen ready
    intro m eqs f slot a active obs tape o
    letI : Meaning := m
    by_cases chosen : Chosen obs a tape o
    · cases chosen with
      | listener n =>
        obtain ⟨_,_,_,out,_⟩ := Transcript.shape shape slot
        exact (h.resultIff packed slot out n (drivers emptyObs (requestAt n))).mpr (here n)
    · exact other m eqs f slot a active obs tape o chosen

theorem allClocks (ok : Rounds.timedEntry bs = some (p,q,d)) :
    ∃ x, wrapper p (extraTick input.budget) (after p q d) = some x ∧
      ∀ drivers, Transcript.Certified bs p drivers ↔
        Listener p q d x drivers ∧ Outside bs p drivers := by
  obtain ⟨seen,ready,cut⟩ := Rounds.fromTimed ok
  obtain ⟨x,packed,_⟩ := cut.publicationWindow
  exact ⟨x,packed,fun _ => cut.split packed seen ready⟩


#print axioms Cut.listener
#print axioms Cut.split
#print axioms allClocks
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
