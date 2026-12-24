import CombinedVerified
import CombinedLedger

/-! The mixed interpretation is selected explicitly. Reuse the receipt
judgment and the earlier profiles without changing either checker. -/
namespace Makoto.S1.CoreVC.Native.Combined
open Bridge
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {k : OpenLoans.Model} {prelude : List UInt8} {pkg : Published.Package}
    {p : Schema.Program} {ds : Linear.Table}

def Guarantees (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package)
    (p : Schema.Program) :=
  ∃ ds, OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧
    Linear.Combined.Verified p ds

theorem sound (ok : check k prelude pkg = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      Guarantees k prelude pkg p := by
  obtain ⟨p,t,read,lowered,record⟩ := ledger ok
  obtain ⟨_,generated,valid⟩ := OpenLoans.validity record
  refine ⟨⟨p,read⟩,?_⟩
  intro q projected
  cases read.unique projected
  exact ⟨t,record,Linear.Combined.fromGoals lowered generated valid⟩

theorem checked (ok : check k prelude pkg = true) (read : OpenLoans.Decoded pkg p)
    (lowered : Linear.Combined.interpret p = some ds) :
    OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧
      Linear.Combined.Verified p ds := by
  obtain ⟨_,record,good⟩ := (sound ok).2 p read
  cases Option.some.inj (good.interpreted.symm.trans lowered)
  exact ⟨record,good⟩

theorem unsupported (read : OpenLoans.Decoded pkg p) (bad : Linear.Combined.interpret p = none) :
    check k prelude pkg ≠ true := by
  intro ok
  obtain ⟨_,_,good⟩ := (sound ok).2 p read
  exact absurd (bad.symm.trans good.interpreted) (by simp)


theorem incorrect (read : OpenLoans.Decoded pkg p) (lowered : Linear.Combined.interpret p = some ds)
    (bad : ¬ Makoto.S1.Correct (Linear.OpenBoxes.program ds)) : check k prelude pkg ≠ true :=
  fun ok => bad (checked ok read lowered).2.correct

/-- A completed payload return without a nested trace refutes acceptance. -/
theorem missingTrace (read : OpenLoans.Decoded pkg p)
    (lowered : Linear.Combined.interpret p = some ds) {i : Nat} {r : Linear.Routine}
    (found : ds[i]? = some (.routine r)) {s t : State} {v : Int} {g : Prop}
    (adm : pre r.fn.base s)
    (ran : Makoto.S1.Run (Linear.OpenBoxes.program ds) (Mutable.block i r.fn) s t (.ret v) g)
    (missing : ¬ ∃ out, Linear.Combined.CompleteTrace ds i r s t v g out) :
    check k prelude pkg ≠ true := by
  intro ok
  have proof := (checked ok read lowered).2.procedures _ _ _ found adm
  exact missing ((proof.exactReturn _ _ _).mp ran)

inductive Profile where
  | prior (choice : OpenBoxes.Profile)
  | agreement
  | combined

def accepts (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package) : Profile → Bool
  | .prior m => OpenBoxes.accepts k prelude pkg m
  | .agreement => BoxAgreement.check k prelude pkg
  | .combined => check k prelude pkg

def Contract (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package)
    (p : Schema.Program) : Profile → Prop
  | .prior m => OpenBoxes.Contract k prelude pkg p m
  | .agreement => ∃ ds, OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧
      Linear.Agreement.Verified p ds
  | .combined => Guarantees k prelude pkg p

theorem family (profile : Profile) (ok : accepts k prelude pkg profile = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      Contract k prelude pkg p profile := by
  cases profile with
  | prior m => exact OpenBoxes.family m ok
  | agreement => exact BoxAgreement.sound ok
  | combined => exact sound ok

#print axioms sound
#print axioms checked
#print axioms unsupported
#print axioms incorrect
#print axioms missingTrace
#print axioms family
end Makoto.S1.CoreVC.Native.Combined
