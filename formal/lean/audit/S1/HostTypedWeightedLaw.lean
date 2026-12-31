import HostTypedGuardedLaw
import HostTypedWeightedDomain

/-! Distinct proofs for the declaration domain, zero case and
    successor case. The extended rows are true in exactly the same
    valuations as the corresponding source preconditions. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


structure Derivation where
  bound : Steps := []
  base : Steps := []
  successor : Steps := []
  deriving Inhabited

def Derivation.arm (d : Derivation) (b : Bool) := if b then d.successor else d.base

abbrev Proofs := List Derivation

def checkBody (p : Schema.Program) (t : Table) (n : Nat) (g : SpecFn) (f : Form) (d : Derivation) (b : Bool) :=
  let args := coordinates g.params.length b
  (requirements n g args).any fun rs =>
    (extend (axis :: rs) (d.arm b)).any fun enhanced =>
      (summarize p t n enhanced (supplied g args) n g.body).any (Form.equal (f.apply args))

def review (p : Schema.Program) (t : Table) (ws : Witnesses) (ds : Proofs) (n : Nat) :=
  decide (t.length = p.specFns.length ∧ ws.length = p.specFns.length ∧ ds.length = p.specFns.length) &&
  p.specFns.zipIdx.all fun (g,i) => (t[i]?).any fun f => (ws[i]?).any fun w =>
    (ds[i]?).any fun d =>
      domain n g w d.bound && checkBody p t n g f d false && checkBody p t n g f d true

variable {p : Schema.Program} {t : Table} {ws : Witnesses} {ds : Proofs} {M : Meaning} {xs : List Int}
    {n i : Nat} {u : Groups.Scheme} {g : SpecFn} {f : Form}

theorem includes (ok : review p t ws ds n = true) (idx : p.specFns[i]? = some g) :
    ∃ f w d, t[i]? = some f ∧ ws[i]? = some w ∧ ds[i]? = some d ∧ domain n g w d.bound = true ∧
      ∀ b, checkBody p t n g f d b = true := by
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (g,i)
    (List.mem_zipIdx_iff_getElem?.mpr idx)
  obtain ⟨f,row,two⟩ := (Option.any_eq_true ..).mp one
  obtain ⟨w,sample,three⟩ := (Option.any_eq_true ..).mp two
  obtain ⟨d,deriv,pass⟩ := (Option.any_eq_true ..).mp three
  simp only [Bool.and_eq_true] at pass
  exact ⟨f,w,d,row,sample,deriv,pass.1.1,fun b => by cases b; exact pass.1.2; exact pass.2⟩

theorem inhabited (ok : review p t ws ds n = true) (idx : p.specFns[i]? = some g) :
    ∃ w, ws[i]? = some w ∧ signature g w.length = true ∧ ∀ M, Admitted p M g w := by
  obtain ⟨_,w,_,_,hit,_,check,_⟩ := includes ok idx
  exact ⟨w,hit,(Bool.and_eq_true_iff.mp check).1,fun m => (witness check p m).2⟩

theorem equation (ordered : Groups.check p u = true) (ok : review p t ws ds n = true)
    (idx : p.specFns[i]? = some g) (row : t[i]? = some f)
    (prior : Prior p t M u i (xs.map Image.int))
    (sig : signature g xs.length = true) (pre : Admitted p M g xs) :
    @mean M p (.given g (xs.map Image.int)) g.body = .int (Form.run xs f) := by
  obtain ⟨summary,w,d,same,_,_,dom,check⟩ := includes ok idx
  rw [row] at same
  cases same
  obtain ⟨b,data,good,equal⟩ := covers (positive dom sig pre)
  rw [← arity sig] at equal
  obtain ⟨rs,guards,h⟩ := (Option.any_eq_true ..).mp (check b)
  obtain ⟨enhanced,pass,body⟩ := (Option.any_eq_true ..).mp h
  obtain ⟨actual,computed,matchForm⟩ := (Option.any_eq_true ..).mp body
  have domainExact := exactDomain p M guards data
  rw [equal] at domainExact
  have facts := axisHolds good (domainExact.mp pre)
  have env : Matches data (supplied g (coordinates g.params.length b))
      (.given g (xs.map Image.int)) := by
    rw [← equal]
    exact supplied_matches _ _ _
  have step := summarized good (preserved facts pass) prior env n (Groups.Scope.root idx _)
    (Groups.atFn ordered idx).2 computed
  rw [step,← Form.same matchForm data,Form.substitution,equal]

theorem laws (ordered : Groups.check p u = true) (ok : review p t ws ds n = true)
    (eqs : Follows p M) (c : Call) : Law p t M c := by
  induction c using (Groups.order p u).induction with
  | h c ih =>
    obtain ⟨i,ds⟩ := c
    intro xs f g same idx row sig pre
    change ds = xs.map Image.int at same
    subst ds
    exact (eqs i g _ idx).1.trans (equation ordered ok idx row ih sig pre)

theorem value (ordered : Groups.check p u = true) (ok : review p t ws ds n = true)
    (eqs : Follows p M) (idx : p.specFns[i]? = some g) (row : t[i]? = some f)
    (sig : signature g xs.length = true) (pre : Admitted p M g xs) :
    @Meaning.value M i (xs.map Image.int) = .int (Form.run xs f) :=
  laws ordered ok eqs (i,xs.map Image.int) rfl idx row sig pre

#print axioms includes
#print axioms inhabited
#print axioms equation
#print axioms laws
#print axioms value
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted
