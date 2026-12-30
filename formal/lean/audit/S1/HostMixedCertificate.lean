import HostMixedSemantic

/-! Separate the reviewed parent from the remaining active requests.
    This is an equivalence for semantic certification. The package checks
    still imply certification, without assuming the converse. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192


namespace Startup
open HostReserve.VC.Package.Echo.Parent (root emptyObs inputsAt)
open Mutex.Accept.Choices (Forced)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {drivers : Drivers}

variable {chain : Mutex.Chain} {rest : Mutex.Machine} {M : Meaning}

inductive Reviewed : ∀ (obs : Machine.Obs), HostReserve.VC.Input → Machine.Tape obs → Prop where
  | main : Reviewed emptyObs root (inputsAt 1)

def Others (bs : List UInt8) (p : Schema.Program) (drivers : Drivers) : Prop :=
  ∀ m, Raw.Full.Goal.Follows p m →
  ∀ f, p.fns[10]? = some f → ∀ a, Awake a → ∀ obs rs,
    ¬ Reviewed obs a rs → @Accepted m bs p drivers f a obs rs

theorem selected (seen : Entry.inspect bs = some (p,chain)) (dec : Raw.decodeAll bs = some p)
    (slot : p.fns[10]? = some f) (out : f.ensures = [])
    (same : drivers emptyObs root = Constructor.Echo.choices p rest) :
    @Accepted M bs p drivers f root emptyObs (inputsAt 1) ↔ PendingJobs p chain rest := by
  letI : Meaning := M
  rw [← iffPendingJobs seen dec slot out]
  unfold Accepted
  rw [same]
  change (∀ o, Coverage.Result p (original o) f (Constructor.Echo.choices p rest) true
    (Dispatch.read bs (original o))) ↔ _
  apply forall_congr'
  intro o
  rw [(opened seen dec slot o).1]
  exact ⟨fun h => h.1,fun h => ⟨h,by simp⟩⟩

theorem certificate (ok : echo bs = some p) (ready : check p = true)
    (seen : Entry.inspect bs = some (p,chain))
    (same : drivers emptyObs root = Constructor.Echo.choices p rest) :
    Certified bs p drivers ↔ PendingJobs p chain rest ∧ Others bs p drivers := by
  obtain ⟨dec,_,entry⟩ := checked ok
  constructor
  · intro cert
    have tested : ∀ m, Raw.Full.Goal.Follows p m → @Requests m bs p drivers :=
      fun m eqs => requests entry (cert.2.2 m eqs).2
    refine ⟨?_,fun m eqs f slot a awake obs tape _ => tested m eqs f slot a awake obs tape⟩
    obtain ⟨m,eqs⟩ := cert.2.1
    cases slot : p.fns[10]? with
    | none => simp [entryShape,slot] at entry
    | some f =>
      obtain ⟨_,_,_,out,_⟩ := shape entry slot
      have active : Awake root := ⟨rfl,rfl,by decide,by decide,by decide⟩
      exact (selected (M := m) seen dec slot out same).mp
        (tested m eqs f slot root active emptyObs (inputsAt 1))
  · rintro ⟨jobs,other⟩
    apply sufficient ok ready
    intro m eqs f slot a awake obs tape
    by_cases chosen : Reviewed obs a tape
    · cases chosen
      obtain ⟨_,_,_,out,_⟩ := shape entry slot
      exact (selected seen dec slot out same).mpr jobs
    · exact other m eqs f slot a awake obs tape chosen

theorem required (ok : echo bs = some p) (ready : check p = true)
    (seen : Entry.inspect bs = some (p,chain))
    (same : drivers emptyObs root = Constructor.Echo.choices p rest)
    (active : @Active M p drivers) : PendingJobs p chain rest ∧ Others bs p drivers :=
  (certificate ok ready seen same).mp (discharge ok ready active)

#print axioms selected
#print axioms certificate
#print axioms required
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
