import HostTypedSymbolicStep

/-! Check both symbolic inputs of each declaration against its
    original equation. Well-founded induction supplies the call rule
    for every concrete argument tuple, with no bound on its size. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def compareBody (p : Schema.Program) (t : Table) (n : Nat)
    (g : SpecFn) (f : Form) (branch : Bool) :=
  let args := coordinates g.params.length branch
  (summarize p t (supplied g args) n g.body).any (Form.equal (f.apply args))

def review (p : Schema.Program) (t : Table) (n : Nat) :=
  decide (t.length = p.specFns.length) && p.specFns.zipIdx.all fun (g,i) =>
    (t[i]?).any fun f =>
      !g.params.isEmpty && Driver.signature g g.params.length &&
      compareBody p t n g f false && compareBody p t n g f true

variable {p : Schema.Program} {t : Table} {M : Meaning} {xs : List Int} {n i : Nat}
    {u : Groups.Scheme} {g : SpecFn} {f : Form}

theorem reviewed (ok : review p t n = true) (idx : p.specFns[i]? = some g)
    (row : t[i]? = some f) :
    g.params ≠ [] ∧ Driver.signature g g.params.length = true ∧
      ∀ b, compareBody p t n g f b = true := by
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (g,i)
    (List.mem_zipIdx_iff_getElem?.mpr idx)
  simp only [row,Option.any_some,Bool.and_eq_true,Bool.not_eq_true'] at one
  exact ⟨by simpa using one.1.1.1,one.1.1.2,fun b => by cases b; exact one.1.2; exact one.2⟩

theorem equation (ordered : Groups.check p u = true) (ok : review p t n = true)
    (idx : p.specFns[i]? = some g) (row : t[i]? = some f)
    (prior : Prior p t M u i (xs.map Image.int))
    (sig : Driver.signature g xs.length = true) (dom : Domain xs) :
    @mean M p (.given g (xs.map Image.int)) g.body = .int (Form.run xs f) := by
  have arity : g.params.length = xs.length := by
    simp only [Driver.signature,Bool.and_eq_true,decide_eq_true_eq] at sig
    exact sig.1.1.2.2.1
  obtain ⟨b,data,good,equal⟩ := covers dom
  rw [← arity] at equal
  have check := (reviewed ok idx row).2.2 b
  obtain ⟨actual,hit,same⟩ := (Option.any_eq_true ..).mp check
  have env : Matches data (supplied g (coordinates g.params.length b))
      (.given g (xs.map Image.int)) := by
    rw [← equal]
    exact supplied_matches _ _ _
  have step := summarized good prior env n (Groups.Scope.root idx _)
    (Groups.atFn ordered idx).2 hit
  rw [step,← Form.same same data,Form.substitution,equal]

theorem laws (ordered : Groups.check p u = true) (ok : review p t n = true)
    (eqs : Follows p M) (c : Call) : Law p t M c := by
  induction c using (Groups.order p u).induction with
  | h c ih =>
    obtain ⟨i,ds⟩ := c
    intro xs f g same idx row sig dom
    change ds = xs.map Image.int at same
    subst ds
    exact (eqs i g _ idx).1.trans (equation ordered ok idx row ih sig dom)

theorem value (ordered : Groups.check p u = true) (ok : review p t n = true)
    (eqs : Follows p M) (idx : p.specFns[i]? = some g) (row : t[i]? = some f)
    (sig : Driver.signature g xs.length = true) (dom : Domain xs) :
    @Meaning.value M i (xs.map Image.int) = .int (Form.run xs f) :=
  laws ordered ok eqs (i,xs.map Image.int) rfl idx row sig dom

theorem inhabited (ok : review p t n = true) (idx : p.specFns[i]? = some g) (row : t[i]? = some f)
    (x : Int) (hx : 0 ≤ x) :
    ∃ rest, Driver.signature g (x :: rest).length = true ∧ Domain (x :: rest) := by
  obtain ⟨nonempty,sig,_⟩ := reviewed ok idx row
  refine ⟨List.replicate (g.params.length-1) 0,?_,hx⟩
  have len := List.length_pos_iff.mpr nonempty
  rw [List.length_cons,List.length_replicate,Nat.sub_add_cancel len]
  exact sig

#print axioms equation
#print axioms laws
#print axioms value
#print axioms inhabited
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
