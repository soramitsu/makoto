import HostMixedLocalFork
import HostMixedLocalReceipt

/-! A dispatch that offers the first child cannot be an allocator
    query. Start the independent task proofs at the actual refusal
    and admission states instead of checking invented task numbers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Entry.Transcript (listen agrees turns)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {a : HostBox.Request emptyObs}
    {s : Clock.Setup} {worker : Raw.Budget} {d : Clock.Delivery} {minimum slice extra : Nat}
    {pick : Profiles.Policy}

theorem noRepeat (prepared : Clock.Prepared bs p a s worker d)
    (scope : inspect p = true) (size : 5 ≤ slice)
    (both : Both (Clock.renew p a minimum slice worker) s d) :
    Quiet p a (Clock.renew p a minimum slice worker) (Guard.launch s) := by
  intro r path i tag q live
  cases hit : queryAt p a q with
  | none => rfl
  | some w =>
    have offer := prepared.newOffer size minimum
    rcases splitRun offer both path with root|⟨law,valid,closed⟩
    · cases root
      have same : q = s.launch := by
        by_cases main : i = 1
        · subst i
          cases Option.some.inj (live.symm.trans s.alone.1)
          rfl
        have absent := s.alone.2 i main
        rw [show (Guard.launch s).tasks.read i = none from absent] at live
        contradiction
      subst q
      obtain ⟨v,act,_⟩ := price (by omega : 0 < slice) hit minimum worker
      rw [offer] at act
      contradiction
    · have row : Tasks.Pool.Valid law 10 r := valid
      exact (closed tag q (row.tasks.2 _ _ live).2.2 w (source scope hit)).elim

theorem protectedRun (prepared : Clock.Prepared bs p a s worker d)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (size : 5 ≤ slice) (both : Both (Clock.renew p a minimum slice worker) s d) :
    let m := Clock.renew p a minimum slice worker
    After m (.running (Guard.launch s)) (JobSafe m) := by
  obtain ⟨joint,slots⟩ := Guard.atLaunch prepared.ready valid
  have ops := Clock.renewRules p a minimum slice worker
  apply (Guard.noReports ops joint slots).mpr
  intro why report
  have path := (Guard.reachedFault ops joint slots).mpr report
  rcases splitRun (prepared.newOffer size minimum) both path with same|⟨_,bad,_⟩
  · contradiction
  exact bad

theorem suffixes (prepared : Clock.Prepared bs p a s worker d)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (scope : inspect p = true) (size : 5 ≤ slice)
    (both : Both (Clock.renew p a minimum slice worker) s d) (i : Nat) :
    Suffixes p a s minimum slice worker i := by
  have free := noRepeat prepared scope size both
  apply (quiet prepared.ready (by omega : 0 < slice) _).mpr
  · exact protectedRun prepared valid size both
  · intro r path j t q live w
    exact free.noQuery path live i w

def Offers (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd rep, listen bs fd = some (p,rep) → ∀ tape, agrees tape rep.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ x, Clock.setup bs (packet pick n tape) = some (p,x) →
      let req := packet pick n tape
      ∃ offer, Clock.Prepared bs p req x worker offer ∧
        Both (Clock.renew p req minimum slice worker) x offer

theorem branches (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (scope : inspect p = true) (paid : 57 ≤ max minimum (38+(extra+1))) (size : 5 ≤ extra+1)
    (ok : Offers pick bs p minimum (extra+1) worker) :
    Launched pick bs p minimum (extra+1) worker := by
  intro fd rep read tape same pos n fuel x seen
  obtain ⟨_,prepared,both⟩ := ok fd rep read tape same pos n fuel x seen
  exact ⟨paid,fun i _ => suffixes prepared valid scope size both i⟩

#print axioms noRepeat
#print axioms protectedRun
#print axioms suffixes
#print axioms branches
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
