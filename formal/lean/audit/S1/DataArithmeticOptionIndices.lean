import DataArithmeticOptionContracts

/-! A successful payload must be nonnegative by an original quantified
    range hypothesis, and smaller than the upper bound in the selected arm. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Optional
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

section
def present (ty : Schema.Ty) (a : Term) := Term.node (.Option ty) .some (.cons a .nil)

def inRange (w : Arms) (j : Nat) (ty : IntTy) :=
  let x := Term.var (.bound j)
  Term.all j (.Int ty) ((w.test.eq (present w.ty x)).imp (x.range ty))

def bounded (hs : List Term) (w : Arms) : Bool :=
  hs.any fun h => match h with
    | .all j (.Int ty) _ => decide (w.ty = Schema.Ty.Int ty ∧ Data.signed ty = false ∧
        h = inRange w j ty) && w.test.skips j
    | _ => false

def upper (p : Schema.Program) (fuel i : Nat) : Term → Option Nat
  | .bin .and (.bin .lt (.var (.bound j)) b) _ => do
    guard (j = i)
    let v ← ClosedTerms.value p fuel (fun _ => none) b
    return v.val.num.toNat
  | _ => none

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {hs : List Term}
    {w : Arms} {a : Term} {i n fuel : Nat}

theorem nonnegative (given : Receipts.Agreement.TrueAt p ρ hs) (ok : bounded hs w = true)
    {d : Image} (inner : Fit p false w.ty d)
    (value : w.test.val p ρ = .node .some [d]) : ∃ j : Nat, d = .int j := by
  obtain ⟨h,mem,pass⟩ := List.any_eq_true.mp ok
  split at pass <;> try contradiction
  rename_i j t _ _
  obtain ⟨exactly,skip⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨ty,unsigned,same⟩ := of_decide_eq_true exactly
  rw [ty] at inner
  cases inner with
  | @int _ z _ =>
    have proof := given _ mem
    rw [same,inRange,Term.holdsAll] at proof
    have range := proof (.int z) (.int (by intro impossible; contradiction))
    rw [Term.holdsImp,Term.holdsEq,Term.apartVal skip (by simp),value] at range
    have fits := (rangeEq _ _).mp (rangeHolds.mp (range (by simp [present,Valuation.with])))
    simp [unsigned,Fits,Valuation.with] at fits
    exact ⟨z.toNat,by rw [Int.toNat_of_nonneg fits.1]⟩

theorem smaller (facts : Follows p m) (ok : upper p fuel i a = some n) {z : Nat}
    (yes : a.holds p (ρ.with (.bound i) (.int z))) : z < n := by
  unfold upper at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,rfl,known,_,rfl⟩ := ok
  have bound := Term.holdsLt.mp (Term.holdsAnd.mp yes).1
  rw [known.property _ facts (by intro _ _ h; contradiction)] at bound
  simp [Valuation.with] at bound
  omega
end

/-! For an indexed option, rule out every payload inconsistent with the
    claimed outcome. Unchecked or exhausted cases cannot exclude a branch. -/
section
structure Target where
  want : Option Int
  equal : Bool

def Target.accepts (t : Target) (r : Option Int) := decide (r = t.want) == t.equal

def Target.Valid (t : Target) (d : Image) := (d = output t.want ↔ t.equal = true)

def failed (p : Schema.Program) (fuel : Nat) (e : ClosedTerms.Bindings) (a : Term) :=
  (ClosedTerms.truth p fuel e a).any fun v => !v.val

def finite (p : Schema.Program) (fuel : Nat) (hs : List Term) (w : Arms) (t : Target) :=
  bounded hs w &&
  (t.accepts none || failed p fuel (fun _ => none) (failedArm hs w.no)) &&
    let body := under hs w.id w.yes
    (upper p fuel w.id body).any fun n =>
      n ≤ 64 && (List.range n).all fun j =>
        t.accepts (some j) || failed p fuel (ClosedTerms.bind (fun _ => none) w.id (.int j)) body

def fulfills (p : Schema.Program) (fuel depth : Nat) (g : Obligation) (a : Term) (t : Target) :=
  g.hyps.any fun h => (parse h).any fun w =>
    decide (Expansion.resolve g.hyps depth a = w.test ∧ h = w.text) &&
      typed g.binders w && finite p fuel g.hyps w t

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {hs : List Term}
    {w : Arms} {a : Term} {t : Target} {g : Obligation} {depth fuel : Nat}

omit m in
theorem accepted {r : Option Int} (ok : t.accepts r = true) :
    t.Valid (output r) := by
  unfold Target.accepts at ok
  unfold Target.Valid
  rw [injective,← beq_iff_eq.mp ok,decide_eq_true_iff]

theorem excluded (facts : Follows p m) {e : ClosedTerms.Bindings} (env : ClosedTerms.Matches e ρ)
    (ok : failed p fuel e a = true) : ¬a.holds p ρ := by
  simp only [failed,Option.any_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨v,_,bad⟩ := ok
  rw [v.property ρ facts env,bad]
  simp

theorem determined (facts : Follows p m) (given : Receipts.Agreement.TrueAt p ρ hs)
    (br : Branch p ρ w) (ok : finite p fuel hs w t = true) :
    t.Valid (w.test.val p ρ) := by
  simp only [finite,Bool.and_eq_true,Bool.or_eq_true,Option.any_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨range,no⟩,n,bounds,_,all⟩ := ok
  have clear : ClosedTerms.Matches (fun _ => none) ρ := by intro _ _ h; contradiction
  rcases br with ⟨val,absent⟩ | ⟨d,inner,val,yes⟩
  · rw [val]
    rcases no with pass | bad
    · exact accepted pass
    exact False.elim (excluded facts clear bad ((fallback given w.no).mpr absent))
  obtain ⟨j,rfl⟩ := nonnegative given range inner val
  have chosen := (beneath given w.id (.int j) w.yes).mpr yes
  have inList := List.mem_range.mpr (smaller facts bounds chosen)
  rcases all j inList with good | bad
  · rw [val]
    exact accepted good
  exact False.elim (excluded facts (ClosedTerms.updated clear w.id (.int j)) bad chosen)

theorem fulfilled (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (given : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : fulfills p fuel depth g a t = true) : t.Valid (a.val p ρ) := by
  simp only [fulfills,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨h,mem,u,_,⟨⟨⟨test,original⟩,kind⟩,pass⟩⟩ := ok
  rw [← Expansion.resolved given depth a,test]
  have held := given h mem
  rw [original] at held
  exact determined facts given (openArms fits kind held) pass
end

#print axioms nonnegative
#print axioms smaller
#print axioms accepted
#print axioms excluded
#print axioms determined
#print axioms fulfilled
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Optional
