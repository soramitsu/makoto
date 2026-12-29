import DataErasedContracts

/-! Every emitted obligation has the same truth condition on the
    original and erased program for compatible carriers. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compatible
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p q : Program}

theorem payload (h : Compatible p q) : payloadType p = payloadType q := by
  funext ty k i
  simp only [payloadType,Static.payload,h.types,h.strip]

theorem opened (h : Compatible p q) : Valuation.opened p = Valuation.opened q := by
  funext ρ ty x d
  simp only [Valuation.opened,h.field]

variable [Meaning]

theorem sem (h : Compatible p q) (t : Term) : t.sem p = t.sem q := by
  induction t <;> funext ρ
  all_goals simp only [Term.sem, *]
  case ite c a b ic ia ib => rw [ic]
  all_goals simp only [h.fits,h.initial,h.opened,h.payload]

theorem valid (h : Compatible p q) (g : Obligation) : g.Valid p ↔ g.Valid q := by
  simp only [Obligation.Valid,h.fits,Term.holds,h.sem]

theorem all (h : Compatible p q) (rows : Rows) : All p rows ↔ All q rows := by
  simp only [All,h.valid]

#print axioms sem
#print axioms valid
#print axioms all
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compatible
