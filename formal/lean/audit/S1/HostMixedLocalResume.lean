import HostMixedLocalRenew

/-! For a checked setup and delivery we can start the two
    invariants at the next copy and the activated pair. If either
    setup check fails, retain the earlier obligation in full. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Entry.Transcript (listen agrees turns)
open ServiceRows ServiceRows.Discharged.Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {a : HostBox.Request emptyObs}
    {s : Clock.Setup} {worker : Raw.Budget} {d : Clock.Delivery} {minimum slice extra : Nat}
    {pick : Profiles.Policy} {y : Clock.Denial}

theorem charged (h : Clock.Denied bs p a s worker d y)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (scope : inspect p = true) (size : 5 ≤ slice)
    (paid : 83 ≤ minimum ∨ 14 ≤ slice)
    (plans : Rejoins (Clock.renew p a minimum slice worker) s d y) (i : Nat) :
    Suffixes p a s minimum slice worker i := by
  obtain ⟨free,quietRun⟩ := afterChoice h size scope paid plans
  have ops := Clock.renewRules p a minimum slice worker
  obtain ⟨joint,slots⟩ := Guard.atLaunch h.prepared.ready valid
  apply (quiet h.prepared.ready (by omega : 0 < slice) _).mpr
  · apply (Guard.noReports ops joint slots).mpr
    exact fun why report => free why ((Guard.reachedFault ops joint slots).mpr report)
  · intro r path j tag q live w
    exact quietRun.noQuery path live i w

def resumeAt (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) : Option (Clock.Setup × Clock.Delivery × Clock.Denial) := do
  let (_,x,z) ← Clock.delivery bs a worker
  let y ← Clock.deny p a x z
  guard (5 ≤ slice && (83 ≤ minimum || 14 ≤ slice))
  return (x,z,y)

theorem prepared (seen : Clock.setup bs a = some (p,s))
    {x : Clock.Setup} (hit : resumeAt bs p a minimum slice worker = some (x,d,y)) :
    x = s ∧ Clock.Denied bs p a s worker d y ∧ 5 ≤ slice ∧ (83 ≤ minimum ∨ 14 ≤ slice) := by
  simp only [resumeAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Prod.exists,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨r,u,z,delivered,v,denial,_,guarded,rfl,rfl,rfl⟩ := hit
  have original := delivered
  cases preparedAt : Clock.prepareDelivery p a s worker <;>
    simp [Clock.delivery,seen,preparedAt] at original
  obtain ⟨rfl,rfl,rfl⟩ := original
  simp only [Calls.guarded,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at guarded
  exact ⟨rfl,(Clock.preparedDelivery delivered).denied denial,guarded⟩

def Pending (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  ∀ fd rep, listen bs fd = some (p,rep) → ∀ tape, agrees tape rep.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → ∀ x, Clock.setup bs (packet pick n tape) = some (p,x) →
      let req := packet pick n tape
      match resumeAt bs p req minimum slice worker with
      | some (_,z,y) => Rejoins (Clock.renew p req minimum slice worker) x z y
      | none => ∀ i, Entry.Transcript.allowance fd ≤ i → Suffixes p req x minimum slice worker i

theorem launched (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (scope : inspect p = true) (room : 57 ≤ minimum)
    (pending : Pending pick bs p minimum slice worker) :
    Launched pick bs p minimum slice worker := by
  intro fd rep read tape same pos n fuel x seen
  refine ⟨Nat.le_trans room (Nat.le_max_left _ _),?_⟩
  have proof := pending fd rep read tape same pos n fuel x seen
  dsimp only at proof
  split at proof
  · rename_i u z y hit
    obtain ⟨rfl,ok,size,paid⟩ := prepared seen hit
    exact fun i _ => charged ok valid scope size paid proof i
  exact proof

theorem certificate {observer bytes : List UInt8} {d : Document} {packet : Packet}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}
    (ok : Receipts.Listener.verify bs observer profile bytes rows = some (d,p,packet,ls))
    (ready : check p = true) (scope : inspect p = true) (room : 57 ≤ minimum)
    (pending : Pending pick bs p minimum (extra+1) worker)
    (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Unseen pick bs p minimum (extra+1) worker steps ∧ OtherReplies pick bs p base steps) ∧
        Ceiling.Front.Adaptive bs p base := by
  obtain ⟨table,_,seen,valid⟩ := Receipts.Listener.checked ok
  have started := launched valid scope room pending
  exact (launchCertificate seen ready (by omega : 38 ≤ minimum) extra prior).trans
    (and_congr ((and_iff_right started).trans (unprepared (Profiles.installed prior) steps))
      (Ceiling.Front.adaptive table.decoded))

#print axioms charged
#print axioms prepared
#print axioms launched
#print axioms certificate
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
