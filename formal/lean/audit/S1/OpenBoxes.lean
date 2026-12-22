import OpenBoxesVerified

/-! The linear interpretation is selected explicitly. Reuse the receipt
judgment and the two earlier profiles without changing either checker. -/
namespace Makoto.S1.CoreVC.Native.OpenBoxes
open Bridge
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {k : OpenLoans.Model} {prelude : List UInt8} {pkg : Published.Package}
    {p : Schema.Program} {ds : Linear.Table}

def Guarantees (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package)
    (p : Schema.Program) :=
  ∃ ds, OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧
    Linear.OpenBoxes.Verified p ds

theorem sound (ok : check k prelude pkg = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      Guarantees k prelude pkg p := by
  obtain ⟨p,t,read,lowered,ok,record⟩ := ledger ok
  obtain ⟨_,generated,valid⟩ := OpenLoans.validity record
  refine ⟨⟨p,read⟩,?_⟩
  intro q projected
  cases read.unique projected
  exact ⟨t,record,Linear.OpenBoxes.fromGoals lowered ok generated valid⟩

theorem checked (ok : check k prelude pkg = true) (read : OpenLoans.Decoded pkg p)
    (lowered : Linear.interpret p = some ds) :
    OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧
      Linear.OpenBoxes.Verified p ds := by
  obtain ⟨_,record,good⟩ := (sound ok).2 p read
  cases Option.some.inj (good.interpreted.symm.trans lowered)
  exact ⟨record,good⟩

theorem unsupported (read : OpenLoans.Decoded pkg p) (bad : Linear.interpret p = none) :
    check k prelude pkg ≠ true := by
  intro ok
  obtain ⟨_,_,good⟩ := (sound ok).2 p read
  exact absurd (bad.symm.trans good.interpreted) (by simp)

theorem rejecting (read : OpenLoans.Decoded pkg p) (lowered : Linear.interpret p = some ds)
    {i : Nat} {r : Linear.Routine} (atFn : ds[i]? = some (.routine r)) {s : State}
    (adm : pre r.fn.base s) {t : Makoto.S1.Frame} {x : Flow Unit}
    (ran : Linear.Walk r.plan (Linear.project r.start s) t x)
    (fault : ¬ (x = .cut ∨ x = .ret () ∧ ∀ j, t j = none)) :
    check k prelude pkg ≠ true := by
  intro ok
  have good := (checked ok read lowered).2
  exact fault (good.checked.owners atFn (good.procedures _ _ _ atFn adm).owned ran)

inductive Profile where
  | words (choice : OpenLoans.Profile)
  | boxes

def accepts (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package) : Profile → Bool
  | .words m => OpenLoans.accepts k prelude pkg m
  | .boxes => check k prelude pkg

def Contract (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package)
    (p : Schema.Program) : Profile → Prop
  | .words m => OpenLoans.Guarantees k prelude pkg p m
  | .boxes => Guarantees k prelude pkg p

theorem family (profile : Profile) (ok : accepts k prelude pkg profile = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      Contract k prelude pkg p profile := by
  cases profile with
  | words m => exact OpenLoans.family m ok
  | boxes => exact sound ok

#print axioms sound
#print axioms checked
#print axioms unsupported
#print axioms rejecting
#print axioms family
end Makoto.S1.CoreVC.Native.OpenBoxes
