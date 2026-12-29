import HostMixedRefusedQuiet

/-! At every recorded listener supporting a setup the alternative
    machines start at one common launch. Nonmatching listeners keep
    the exact outcome for their own driver, oracle and budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}

namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}

section
open Entry.Transcript (Report listen agrees turns trial)
variable {pick : Profiles.Policy} {minimum slice extra : Nat}
    {fd : Int} {report : Report emptyObs} {rs : Machine.Tape emptyObs}
    {c : Raw.Config Raw.Window} {t : Store}

theorem fromCheckpoint (read : listen bs fd = some (p,report)) (same : agrees rs report.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (boot : Boot p (trial fd) f c t)
    (seen : Clock.setup bs (packet pick n rs) = some (p,s)) :
    checkpoint report rs 0 n 38 (packet pick n rs).oracle f t = s.initial := by
  have enough : Entry.Transcript.allowance fd ≤ 38 := by
    simp [Entry.Transcript.allowance,Int.not_lt.mpr yes]
  have atEntry := arrived (i := 0) (o := chosen pick n) read same yes fuel enough boot
  have h := Clock.ready seen
  rw [Dispatch.read,EchoLock.decodeExact,h.decoded] at atEntry
  change Dispatch.start p (recap (packet pick n rs) 38) = .handoff _ at atEntry
  exact Dispatch.Result.handoff.inj (atEntry.symm.trans h.start)

variable {base : Drivers}

theorem actualAt (read : listen bs fd = some (p,report)) (same : agrees rs report.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (wide : Entry.Transcript.allowance fd ≤ i)
    (boot : Boot p (trial fd) f c t) (seen : Clock.setup bs (packet pick n rs) = some (p,s))
    (use : Profiles.Uses pick p base minimum worker (.renewable extra))
    (room : 38 ≤ minimum) :
    (∀ u, let req := actual (input 0 n i) u rs
          Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)) ↔
      57 ≤ max minimum (38+(extra+1)) ∧
        Suffixes p (packet pick n rs) s minimum (extra+1) worker i := by
  refine Iff.trans ?_ (alternativesAt (Clock.ready seen) room (Nat.zero_lt_succ extra) worker i)
  apply forall_congr'
  intro u
  have node : checkpoint report rs 0 n i u f t = s.initial :=
    fromCheckpoint read same yes fuel boot seen
  dsimp only
  rw [arrived read same yes fuel wide boot,issued use n i rs,node]
  exact Iff.rfl

def Launched (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ s, Clock.setup bs (packet pick n rs) = some (p,s) →
      57 ≤ max minimum (38+slice) ∧
        ∀ i, Entry.Transcript.allowance fd ≤ i →
          Suffixes p (packet pick n rs) s minimum slice worker i

def Unprepared (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → (∀ s, Clock.setup bs (packet pick n rs) ≠ some (p,s)) →
      ∀ i, Entry.Transcript.allowance fd ≤ i → ∀ u,
        let req := actual (input 0 n i) u rs
        Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)

theorem bySetup (room : 38 ≤ minimum)
    (use : Profiles.Uses pick p base minimum worker (.renewable extra)) :
    Successful bs p base ↔
      Launched pick bs p minimum (extra+1) worker ∧ Unprepared pick bs p base := by
  constructor
  · intro all
    refine ⟨?_,fun fd r read rs same yes n fuel _ i wide => all fd r read rs same yes n i fuel wide⟩
    intro fd r read rs same yes n fuel s seen
    obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
    have each := fun i (wide : Entry.Transcript.allowance fd ≤ i) =>
      (actualAt read same yes fuel wide boot seen use room).mp (all fd r read rs same yes n i fuel wide)
    exact ⟨(each _ (Nat.le_refl _)).1,fun i wide => (each i wide).2⟩
  rintro ⟨live,other⟩ fd r read rs same yes n i fuel wide
  by_cases hit : ∃ s, Clock.setup bs (packet pick n rs) = some (p,s)
  · obtain ⟨s,seen⟩ := hit
    obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
    obtain ⟨paid,after⟩ := live fd r read rs same yes n fuel s seen
    exact (actualAt read same yes fuel wide boot seen use room).mpr ⟨paid,after i wide⟩
  exact other fd r read rs same yes n fuel (fun s seen => hit ⟨s,seen⟩) i wide

theorem launchCertificate (ok : echo bs = some p) (ready : check p = true)
    (room : 38 ≤ minimum) (extra : Nat) (prior : Drivers) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Launched pick bs p minimum (extra+1) worker ∧ Unprepared pick bs p base) ∧
        OutsideAtZero bs p base :=
  (Offset.certificate ok ready _).trans
    (and_congr (bySetup room (Profiles.installed prior)) unmatchedAt)

#print axioms fromCheckpoint
#print axioms actualAt
#print axioms bySetup
#print axioms launchCertificate
end

/-! Transfer the full allocator family to one selected post-launch
    service under an explicit no-reader condition. The condition only
    needs to hold on safe reference schedules. The alternatives remain
    quantified for every request lacking a selected setup. -/

section
open Entry.Transcript (listen agrees turns)
variable {pick : Profiles.Policy} {minimum slice extra : Nat}

def NoLater (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ s, Clock.setup bs (packet pick n rs) = some (p,s) →
      let a := packet pick n rs
      let m := Clock.renew p a minimum slice worker
      After m (.running (Guard.launch s)) (JobSafe m) →
        ∀ i, Entry.Transcript.allowance fd ≤ i → Silent p m s (recap a i).budget

theorem selectedSuffix (seen : Clock.setup bs a = some (p,s))
    (valid : Package.Echo.Entrants.check p = true) (size : 5 ≤ extra+1) :
    let m := Clock.renew p a minimum (extra+1) worker
    After m (.running (Guard.launch s)) (JobSafe m) ↔
      Profiles.suffix p a s worker minimum (extra+1) := by
  obtain ⟨joint,slots⟩ := Guard.atLaunch (Clock.ready seen) valid
  have iff := Guard.noReports (Clock.renewRules p a minimum (extra+1) worker) joint slots
  exact iff.trans (Profiles.delivered seen valid size)

theorem afterLaunch (valid : Package.Echo.Entrants.check p = true)
    (paid : 57 ≤ max minimum (38+(extra+1))) (size : 5 ≤ extra+1)
    (silent : NoLater pick bs p minimum (extra+1) worker) :
    Launched pick bs p minimum (extra+1) worker ↔ Renewed pick bs p minimum (extra+1) worker := by
  constructor
  · intro all fd r read rs same yes n fuel s seen
    have each := (all fd r read rs same yes n fuel s seen).2
    have test := each _ (Nat.le_refl _)
    exact (selectedSuffix seen valid size).mp
      (selectedAfter (Clock.ready seen) (Nat.zero_lt_succ extra) test)
  intro all fd r read rs same yes n fuel s seen
  have safe := (selectedSuffix seen valid size).mpr (all fd r read rs same yes n fuel s seen)
  refine ⟨paid,?_⟩
  intro i wide
  exact (quiet (Clock.ready seen) (Nat.zero_lt_succ extra)
    (silent fd r read rs same yes n fuel s seen safe i wide)).mpr safe

theorem silentCertificate (ok : echo bs = some p) (ready : check p = true)
    (valid : Package.Echo.Entrants.check p = true) (room : 38 ≤ minimum)
    (paid : 57 ≤ max minimum (38+(extra+1))) (size : 5 ≤ extra+1)
    (silent : NoLater pick bs p minimum (extra+1) worker) (prior : Drivers) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Renewed pick bs p minimum (extra+1) worker ∧ Unprepared pick bs p base) ∧
        OutsideAtZero bs p base :=
  (launchCertificate ok ready room extra prior).trans
    (and_congr (and_congr (afterLaunch valid paid size silent) Iff.rfl) Iff.rfl)

#print axioms selectedSuffix
#print axioms afterLaunch
#print axioms silentCertificate
end

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
