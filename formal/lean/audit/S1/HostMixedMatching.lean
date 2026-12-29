import HostMixedListener

/-! On a matching successful listener transcript only scheduler
    obligations survive. Preserve the unused tape, fresh stock and
    cursor in the node on which the actual scheduler starts. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

open Entry.Transcript (Report listen agrees turns trial adjust finishAt)
variable {fd : Int} {rs : Machine.Tape emptyObs} {r : Report emptyObs}
  {i n m : Nat} {o : Heap.Oracle} {c : Raw.Config Raw.Window} {t : Store}

def checkpoint (r : Report emptyObs) (rs : Machine.Tape emptyObs) (i n m : Nat)
    (o : Heap.Oracle) (f : Func) (t : Store) : Node emptyObs :=
  let req := actual (input i n m) o rs
  let memory := finishAt r rs i (HostBox.start req f t).stock
  ⟨r.ctrl,memory,fun _ => none⟩

theorem arrived (read : listen bs fd = some (p,r)) (same : agrees rs r.log)
    (accepted : 0 ≤ fd) (fuel : turns fd ≤ n) (room : Entry.Transcript.allowance fd ≤ m)
    (init : Boot p (trial fd) f c t) :
    Dispatch.read bs (actual (input i n m) o rs) = .handoff (checkpoint r rs i n m o f t) := by
  obtain ⟨g,z,u,other,result⟩ := Dispatch.routed read rs same o i n m
  cases Option.some.inj (other.2.1.symm.trans init.2.1)
  cases Option.some.inj (other.2.2.2.symm.trans init.2.2.2)
  dsimp only at result
  rw [if_pos (And.intro fuel room),if_neg (Int.not_lt.mpr accepted)] at result
  exact result

inductive Recorded (bs : List UInt8) (p : Schema.Program) :
    ∀ (obs : Machine.Obs), HostReserve.VC.Input → Machine.Tape obs → Prop where
  | matchTape {fd : Int} {r : Report emptyObs} {tape : Machine.Tape emptyObs}
      (i n m : Nat) (read : listen bs fd = some (p,r)) (same : agrees tape r.log) :
      Recorded bs p emptyObs (input i n m) tape

def Jobs (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → ∀ i n m,
    ¬ Reviewed emptyObs (input i n m) rs → 0 ≤ fd → turns fd ≤ n →
    Entry.Transcript.allowance fd ≤ m → ∀ f c t, Boot p (trial fd) f c t → ∀ o,
      let a := input i n m
      let run := machine p a.budget o (drivers emptyObs a)
      After run (Tasks.initial 10 (checkpoint r rs i n m o f t)) (JobSafe run)

def Unrecorded (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ a, Awake a → ∀ obs tape, ¬ Reviewed obs a tape → ¬ Recorded bs p obs a tape → ∀ o,
    let req := actual a o tape
    Runtime p req (drivers obs a) (Dispatch.read bs req)

theorem partition : Outstanding bs p drivers ↔ Jobs bs p drivers ∧ Unrecorded bs p drivers := by
  constructor
  · intro all
    refine ⟨?_,fun a active obs tape other _ => all a active obs tape other⟩
    intro fd r read tape same i n m other accepted fuel room f c t start o
    have awake : Awake (input i n m) := by
      refine ⟨rfl,rfl,show 1 < (3 : Nat) by decide,?_,?_⟩
      · change 1 < m
        simp [Entry.Transcript.allowance,Int.not_lt.mpr accepted] at room
        omega
      · change 1 < n
        simp [turns,Int.not_lt.mpr accepted] at fuel
        omega
    have approved := all _ awake _ tape other o
    dsimp only at approved
    rw [arrived read same accepted fuel room start] at approved
    exact approved
  · rintro ⟨jobs,others⟩ a active obs tape other o
    by_cases recorded : Recorded bs p obs a tape
    · cases recorded with
      | @matchTape fd r tape i n m read same =>
        by_cases cut : fd < 0 ∨ n < turns fd ∨ m < Entry.Transcript.allowance fd
        · exact returned (.captured i n m read same cut) o _
        have accepted : 0 ≤ fd := by omega
        have fuel : turns fd ≤ n := by omega
        have room : Entry.Transcript.allowance fd ≤ m := by omega
        obtain ⟨f,c,t,start,_⟩ := Dispatch.routed read tape same o i n m
        dsimp only
        rw [arrived read same accepted fuel room start]
        exact jobs fd r read tape same i n m other accepted fuel room f c t start o
    · exact others a active obs tape other recorded o

theorem operational {chain : Mutex.Chain} {rest : Mutex.Machine}
    (ok : echo bs = some p) (ready : check p = true)
    (seen : Entry.inspect bs = some (p,chain))
    (same : drivers emptyObs root = Constructor.Echo.choices p rest) :
    Certified bs p drivers ↔ PendingJobs p chain rest ∧ Jobs bs p drivers ∧
      Unrecorded bs p drivers := by
  rw [characterized ok ready seen same,partition]

#print axioms arrived
#print axioms partition
#print axioms operational
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
