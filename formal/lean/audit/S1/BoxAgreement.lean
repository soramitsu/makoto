import BoxAgreementVerified

/-! The additional check can only narrow the linear profile. Both
checks run on the very same Core and supplied release. -/
namespace Makoto.S1.CoreVC.Native.BoxAgreement
open Bridge
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000


def extra (x : Published.Package) : Option Bool := do
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let ds ← Linear.interpret p
  return ds.all Linear.Agreement.item

def check (k : OpenLoans.Model) (prelude : List UInt8) (x : Published.Package) :=
  OpenBoxes.check k prelude x && (extra x).getD false

variable {k : OpenLoans.Model} {prelude : List UInt8} {pkg : Published.Package}
    {p : Schema.Program} {ds : Linear.Table}

theorem inspect (ok : check k prelude pkg = true) :
    ∃ p t, OpenLoans.Decoded pkg p ∧ Linear.interpret p = some t ∧
      OpenLoans.Ledger k prelude pkg (t.map Linear.erase) ∧ Linear.Agreement.Verified p t := by
  obtain ⟨prior,more⟩ := Bool.and_eq_true_iff.mp ok
  have accepted : extra pkg = some true := by cases h : extra pkg <;> simp [h] at more ⊢; exact more
  have checked : OpenBoxes.inspect k prelude pkg = some true := by
    unfold OpenBoxes.check at prior
    cases h : OpenBoxes.inspect k prelude pkg <;> simp [h] at prior ⊢
    exact prior
  simp only [OpenBoxes.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨_,_,_,_,_,_,tree,read,q,decode,t,interp,_,_,_,_,_,_,_,_,
    ⟨⟨⟨⟨_,core,_,_⟩,_⟩,_⟩,_⟩,_⟩ := checked
  have projected : OpenLoans.Decoded pkg q := ⟨256,tree,core,decode⟩
  have good := OpenBoxes.checked prior projected interp
  simp only [extra,read,decode,interp,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq] at accepted
  exact ⟨q,t,projected,interp,good.1,Linear.Agreement.extension good.2 accepted⟩

theorem sound (ok : check k prelude pkg = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      ∃ ds, OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧ Linear.Agreement.Verified p ds := by
  obtain ⟨p,t,read,_,record,good⟩ := inspect ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q projected
  cases read.unique projected
  exact ⟨t,record,good⟩

theorem checked (ok : check k prelude pkg = true) (read : OpenLoans.Decoded pkg p)
    (lowered : Linear.interpret p = some ds) : Linear.Agreement.Verified p ds := by
  obtain ⟨_,_,good⟩ := (sound ok).2 p read
  cases Option.some.inj (good.previous.interpreted.symm.trans lowered)
  exact good

#print axioms inspect
#print axioms sound
#print axioms checked
end Makoto.S1.CoreVC.Native.BoxAgreement
