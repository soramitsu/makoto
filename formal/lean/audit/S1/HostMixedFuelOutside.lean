import HostMixedFuelCompare
import HostMixedCursorCertificate
import HostMixedProfiles

/-! Unrecorded inputs need one entry execution per fuel, depth,
    world, tape and oracle. A successful constructor passes its exact
    node to the scheduler at every clock which can reach that node. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}

variable {a : HostReserve.VC.Input} {tape : Machine.Tape obs} {base : Drivers}

theorem awakeAt (active : Awake a) (room : 1 < i) : Awake (Profiles.atStep a i) :=
  ⟨active.1,active.2.1,active.2.2.1,room,active.2.2.2.2⟩

theorem recordedAt (ok : Recorded bs p obs a tape) (i : Nat) :
    Recorded bs p obs (Profiles.atStep a i) tape := by
  cases ok with
  | matchTape pos n m read same => exact .matchTape pos n i read same

theorem notAt (miss : ¬ Recorded bs p obs a tape) (i : Nat) :
    ¬ Recorded bs p obs (Profiles.atStep a i) tape :=
  fun ok => miss (recordedAt ok a.budget.steps)

def residual (p : Schema.Program) (base : Drivers) (a : HostReserve.VC.Input)
    (o : Heap.Oracle) (tape : Machine.Tape obs) : Dispatch.Result obs → Prop
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff q => ∀ i, 1 < i → q.ctrl.ticks < i →
    Runtime p (actual (Profiles.atStep a i) o tape) (base obs (Profiles.atStep a i)) (.handoff q)

def Tests (bs : List UInt8) (p : Schema.Program) (base : Drivers) : Prop :=
  ∀ a, Awake a → a.next = 0 → a.budget.steps = a.fuel →
    ∀ obs tape, ¬ Recorded bs p obs a tape → ∀ o,
      residual p base a o tape (Dispatch.start p (actual a o tape))

theorem necessary (dec : Raw.decodeAll bs = some p) (h : OutsideAtZero bs p base) :
    Tests bs p base := by
  intro a active zero _ obs tape missed o
  have start := h a active zero obs tape missed o
  simp only [Dispatch.read,EchoLock.decodeExact,dec] at start
  cases got : Dispatch.start p (actual a o tape) with
  | ordinary out =>
    rw [got] at start
    cases out <;> exact start
  | handoff q =>
    intro i pos enough
    have later := h (Profiles.atStep a i) (awakeAt active pos) zero obs tape (notAt missed i) o
    have result := Dispatch.handoff.mp got
    obtain ⟨f,c,t,arrived⟩ := result
    have done : Dispatch.start p (actual (Profiles.atStep a i) o tape) = .handoff q :=
      Dispatch.handoff.mpr ⟨f,c,t,recapped (a := actual a o tape) (m := i) arrived enough⟩
    simp only [Dispatch.read,EchoLock.decodeExact,dec,done] at later
    exact later


#print axioms awakeAt
#print axioms recordedAt
#print axioms notAt
#print axioms necessary
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Ceiling
