import DataArithmeticAccess

/-! Check arithmetic claims using aliases of known sequence reads.
    Exact read and write identities can also discharge the conclusion directly. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ReadAlias
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def addressed : Term → Bool
  | .bin .eq _ (.get ..) | .bin .eq _ (.set ..) => true
  | _ => false

def congruent (vs : List Var) (hs : List Term) (es : Edges) (n : Nat) : Term → Bool
  | .bin .eq x y => lower vs hs es n 8 x == lower vs hs es n 8 y
  | .bin .imp _ b => congruent vs hs es n b
  | .bin .and a b => congruent vs hs es n a && congruent vs hs es n b
  | _ => false

def check (n : Nat) (g : Obligation) :=
  let x := extend n (Receipts.Intervals.split g)
  g.hyps.length ≤ 64 && g.hyps.any addressed &&
    (congruent x.binders x.hyps (Ranges.network (additional x)) n x.claim ||
      stronger (n+4) (Division.enlarge n x))

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {vs : List Var} {hs : List Term}
    {es : Edges} {n : Nat} {t : Term} {g : Obligation}

theorem agreed (typed : Receipts.Fields.Appropriate p ρ vs)
    (facts : Receipts.Agreement.TrueAt p ρ hs) (known : Ordered p ρ es)
    (ok : congruent vs hs es n t = true) : t.holds p ρ := by
  fun_induction congruent vs hs es n t
  · have same := congrArg (fun x => Term.val p x ρ) (beq_iff_eq.mp ok)
    simpa only [Term.holdsEq,lowered typed facts known] using same
  · rename_i ih
    exact fun _ => ih ok
  · rename_i left right
    exact ⟨left (Bool.and_eq_true_iff.mp ok).1,right (Bool.and_eq_true_iff.mp ok).2⟩
  contradiction

theorem sound (ok : check n g = true) : g.Valid p := by
  apply Receipts.Intervals.combined
  intro ρ typed facts
  have learned := extended (n := n) (g := Receipts.Intervals.split g) typed facts
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with direct | arithmetic
  · exact agreed typed learned
      (Ranges.justified (introduced (g := extend n (Receipts.Intervals.split g)) learned)) direct
  exact strongerValid arithmetic ρ typed
    (Division.enlarged (g := extend n (Receipts.Intervals.split g)) learned)

open Carriers.Live

def method (fuel rounds : Nat) : Method where
  solve p c := (Division.method fuel rounds).solve p c || check rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | new
    · exact (Division.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (sound new)

omit [Meaning] in
theorem retains {fuel : Nat} {c : Claim} (ok : (Arithmetic.method fuel n).solve p c = true) :
    (method fuel n).solve p c = true :=
  Bool.or_eq_true_iff.mpr (.inl (Division.retained (Bands.retains ok)))

omit [Meaning] in
theorem reduces {fuel i : Nat} {c : Claim} {t : Packet}
    (left : (c,i) ∈ work (method fuel n) p t) : (c,i) ∈ work (equations fuel) p t := by
  apply Arithmetic.refines (rounds := n)
  obtain ⟨index,miss⟩ := originalIndex.mp left
  refine originalIndex.mpr ⟨index,Bool.eq_false_iff.mpr ?_⟩
  intro old
  have kept := retains old
  rw [miss] at kept
  contradiction

#print axioms retains
#print axioms reduces
#print axioms agreed
#print axioms sound
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.ReadAlias
