import HostFiniteDivRem

/-! Truncation, reconstruction, strict remainder bound and sign
    read from the original specification and lemma questions. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def q := app 2 (i 0) (i 1)
def remTerm := app 3 (i 0) (i 1)
def mag (x : Term) := Term.app 1 (.cons x .nil)
def positiveCase : Rule :=
  ⟨vars,[.bin .ge (i 0) (.int 0)],q.eq (.bin .div (i 0) (i 1))⟩
def negativeCase : Rule :=
  ⟨vars,[.not (.bin .ge (i 0) (.int 0))],q.eq (.neg (.bin .div (.neg (i 0)) (i 1)))⟩
def recover : Rule :=
  ⟨vars,[],(i 0).eq (.bin .add (.bin .mul q (i 1)) remTerm)⟩
def smaller : Rule :=
  ⟨vars,[(i 1).ne (.int 0)],(mag remTerm).lt (mag (i 1))⟩
def sign : Rule :=
  ⟨vars,[],.bin .or (remTerm.eq (.int 0))
    (.bin .iff (remTerm.lt (.int 0)) ((i 0).lt (.int 0)))⟩

def identities := [positiveCase,negativeCase,recover,smaller,sign]

variable {p : Schema.Program} {g : Obligation} [Meaning]

theorem lemmasValid (law : Equations) : ∀ u ∈ identities, u.Valid p := by
  intro u mem
  simp only [identities,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  all_goals
    intro ρ typed facts
    obtain ⟨n,d,left,right⟩ := integers typed
    simp only [positiveCase,negativeCase,recover,smaller,sign,q,mag,remTerm,i,app,
      Term.holdsEq,Term.holdsOr,Term.holdsIff,Term.holdsLt,Term.valBin,Term.valNeg,
      Term.valApp,Term.valVar,Term.valInt,Term.valCons,Term.valNil,Image.childrenNode,
      left,right,law.quot,law.rem,law.abs,Image.numInt,numeric]
  · have guard := facts _ List.mem_cons_self
    simp only [i,Term.holdsGe,Term.valVar,Term.valInt,left,Image.numInt] at guard
    rw [Int.tdiv_eq_ediv_of_nonneg guard]
  · have guard := facts _ List.mem_cons_self
    simp only [i,Term.holdsNot,Term.holdsGe,Term.valVar,Term.valInt,left,Image.numInt] at guard
    rw [negative (by omega : n < 0)]
  · rw [Int.tdiv_mul_add_tmod]
  · have guard := facts _ List.mem_cons_self
    have hd : d ≠ 0 := by simpa [i,right,Image.int] using guard
    rw [Int.natAbs_tmod]
    have := Nat.mod_lt n.natAbs (Int.natAbs_pos.mpr hd)
    omega
  · by_cases h : 0 ≤ n
    · have := Int.tmod_nonneg d h
      exact Or.inr (by omega)
    · have := Int.tmod_nonneg d (show 0 ≤ -n by omega)
      rw [Int.neg_tmod] at this
      by_cases zero : n.tmod d = 0
      · exact Or.inl (congrArg Image.int zero)
      · exact Or.inr (by omega)

def declaration (g : Obligation) : Bool :=
  decide (g.claim ∈ g.hyps) || identities.any (·.matches g)

theorem declarationValid (law : Equations) (ok : declaration g = true) : g.Valid p := by
  simp only [declaration,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with mem | ⟨u,member,hit⟩
  · exact fun _ _ facts => facts _ mem
  · exact Rule.sound (lemmasValid law u member) hit

#print axioms declarationValid
end Makoto.S1.HostReserve.VC.Package.DivRem
