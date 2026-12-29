import HostMixedPairEndpoint

/-! For the previously unprepared recordings, separate all
    successful two-cell prefixes from cases that require the
    original runtime. Preserve the full oracle and residual pool. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 3700000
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

namespace Prefix
variable {minimum slice extra : Nat} {base : Drivers} {pick : Profiles.Policy}

section
open Entry.Transcript (Report listen agrees turns trial)
variable {fd : Int} {report : Report emptyObs} {rs : Machine.Tape emptyObs}
    {x : Start} {c : Raw.Config Raw.Window} {t : Store} {steps : Nat}

theorem initialAt (read : listen bs fd = some (p,report)) (same : agrees rs report.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (boot : Boot p (trial fd) f c t)
    (h : Checked p (packet pick n rs) x) :
    checkpoint report rs 0 n i u f t = x.initial := by
  have enough : Entry.Transcript.allowance fd ≤ 38 := by
    simp [Entry.Transcript.allowance,Int.not_lt.mpr yes]
  have term := arrived (i := 0) (o := chosen pick n) read same yes fuel enough boot
  have parsed := (Entry.Transcript.reviewed read).decoded
  simp only [Entry.Transcript.read,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at parsed
  obtain ⟨prog,decoded,_,_,eq,rfl⟩ := parsed
  subst prog
  rw [Dispatch.read,decoded] at term
  change Dispatch.start p (recap (packet pick n rs) 38) = .handoff _ at term
  exact Dispatch.Result.handoff.inj (term.symm.trans h.start)

theorem residualAt (read : listen bs fd = some (p,report)) (same : agrees rs report.log)
    (yes : 0 ≤ fd) (fuel : turns fd ≤ n) (wide : Entry.Transcript.allowance fd ≤ i)
    (boot : Boot p (trial fd) f c t) (h : Checked p (packet pick n rs) x)
    (use : Profiles.Uses pick p base minimum worker (.renewable extra))
    (room : 38 ≤ minimum) (steps : Nat) :
    (∀ u, let req := actual (input 0 n i) u rs
          Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)) ↔
      Pending p (packet pick n rs) x minimum (extra+1) worker i steps := by
  refine Iff.trans ?_ (h.pending room (Nat.zero_lt_succ extra) worker i steps)
  apply forall_congr'
  intro u
  dsimp only
  rw [arrived read same yes fuel wide boot,issued use n i rs,initialAt read same yes fuel boot h]
  exact Iff.rfl

def More (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (minimum slice : Nat) (worker : Raw.Budget) (steps : Nat) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → (∀ s, Clock.setup bs (packet pick n rs) ≠ some (p,s)) →
      ∀ x, Checked p (packet pick n rs) x →
        ∀ i, Entry.Transcript.allowance fd ≤ i →
          Pending p (packet pick n rs) x minimum slice worker i steps

def Fallback (pick : Profiles.Policy) (bs : List UInt8) (p : Schema.Program)
    (base : Drivers) : Prop :=
  ∀ fd r, listen bs fd = some (p,r) → ∀ rs, agrees rs r.log → 0 ≤ fd →
    ∀ n, turns fd ≤ n → beforeAccept p (packet pick n rs) = none →
      ∀ i, Entry.Transcript.allowance fd ≤ i → ∀ u,
        let req := actual (input 0 n i) u rs
        Runtime p req (base emptyObs (input 0 n i)) (Dispatch.read bs req)

theorem divide (room : 38 ≤ minimum)
    (use : Profiles.Uses pick p base minimum worker (.renewable extra)) (steps : Nat) :
    Unprepared pick bs p base ↔
      More pick bs p minimum (extra+1) worker steps ∧ Fallback pick bs p base := by
  constructor
  · intro all
    constructor
    · intro fd r read rs same yes n fuel unavailable x h i wide
      obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
      exact (residualAt read same yes fuel wide boot h use room steps).mp
        (all fd r read rs same yes n fuel unavailable i wide)
    intro fd r read rs same yes n fuel miss
    apply all fd r read rs same yes n fuel
    intro s seen
    rw [(eligible (Clock.ready seen)).recorded] at miss
    contradiction
  rintro ⟨more,other⟩ fd r read rs same yes n fuel unavailable i wide
  cases hit : beforeAccept p (packet pick n rs) with
  | none => exact other fd r read rs same yes n fuel hit i wide
  | some x =>
    obtain ⟨_,_,_,_,g,c,t,boot,_⟩ := Entry.Transcript.listener read
    exact (residualAt read same yes fuel wide boot (checked hit) use room steps).mpr
      (more fd r read rs same yes n fuel unavailable x (checked hit) i wide)

theorem certificate (ok : echo bs = some p) (ready : check p = true)
    (room : 38 ≤ minimum) (extra : Nat) (prior : Drivers) (steps : Nat) :
    let base := Profiles.install pick p minimum worker (.renewable extra) prior
    Certified bs p (relative base) ↔
      (Launched pick bs p minimum (extra+1) worker ∧
        (More pick bs p minimum (extra+1) worker steps ∧ Fallback pick bs p base)) ∧
        OutsideAtZero bs p base :=
  (launchCertificate ok ready room extra prior).trans
    (and_congr (and_congr Iff.rfl (divide room (Profiles.installed prior) steps)) Iff.rfl)

#print axioms initialAt
#print axioms residualAt
#print axioms divide
#print axioms certificate
end

/-! An executable witness for a refused listener. Read the real
    pre-accept tape, compare each recorded reply and recover the two
    allocation sites, the retry path and the failing original service. -/

section
open Entry.Transcript (Report Log listen agrees turns)
variable {fd : Int} {report : Report emptyObs} {rs : Machine.Tape emptyObs}
    {x : Start} {left right : Int}

def tapeAt (rs : Machine.Tape emptyObs) : Log → Bool
  | [] => true
  | (site,r)::tail =>
    (rs 0 site).val.status == r.status && (rs 0 site).val.written == r.written &&
      tapeAt (Machine.tail rs) tail

theorem matchedTape {log : Log} (ok : tapeAt rs log = true) : agrees rs log := by
  induction log generalizing rs with
  | nil => trivial
  | cons item tail ih =>
    obtain ⟨site,r⟩ := item
    simp only [tapeAt,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨by
      obtain ⟨v,w⟩ := r
      obtain ⟨⟨rfl,rfl⟩,_⟩ := ok
      rfl,ih ok.2⟩

def review (p : Schema.Program) (report : Report emptyObs) (fd : Int) (pick : Profiles.Policy)
    (n : Nat) (rs : Machine.Tape emptyObs) : Option (Start × Int × Int) := do
  guard (tapeAt rs report.log && decide (0 ≤ fd ∧ turns fd ≤ n))
  let x ← beforeAccept p (packet pick n rs)
  let f ← p.fns[10]?
  let some (_,_,.retry left right) := Relay.Entry.Socket.decidePath p f x.parent | none
  return (x,left,right)

#print axioms matchedTape
end

end Prefix
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
