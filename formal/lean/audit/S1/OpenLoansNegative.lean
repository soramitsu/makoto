import OpenLoansSample

/-! Two decoded edits. The first must be rejected solely from an invalid execution.
The second gives the same root to the writer and reader. -/
namespace Makoto.S1.CoreVC.Native.OpenLoans
open Bridge
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

namespace Negative
open Sample
def raw := (prog.fns[7]?).get (by core_refl)
def numeral (s : String) : Schema.Spec := ⟨.Int s,.Int .U32,raw.span⟩
def claim : Schema.Spec := ⟨.Binary .Eq (numeral "0") (numeral "1"),.Bool,raw.span⟩

def replaceMain (body : List Schema.Stmt) :=
  {prog with fns := prog.fns.set 7 {raw with body := some body}}

def bad := replaceMain [⟨.Ghost (.Assert claim .Auto),0,raw.span⟩,⟨.Return none,1,raw.span⟩]
def ds := (Mutable.OpenLoans.decode bad).getD []

def read : Option Mutable.Fn := do
  let .proc f ← ds[7]? | none
  return f
def entry := read.get (by core_refl)

theorem interpretedBad : Mutable.OpenLoans.decode bad = some ds := by core_refl
theorem location : ds[7]? = some (.proc entry) := by core_refl
theorem generatedBad : (Mutable.generate ds).map List.length = some 3 := by core_refl

theorem unsound : ¬ Makoto.S1.Correct (Mutable.program ds) := by
  intro good
  have adm : pre entry.base (initial []) :=
    ⟨[],rfl,by core_refl,by simp,by
      rw [show entry.base.requires = [] by core_refl]; simp [Bridge.clauses]⟩
  have failed : ∃ h, Makoto.S1.Run (Mutable.program ds) (Mutable.block 7 entry)
      (initial []) (initial []) (.ret 0) h ∧ ¬h := by
    rw [Mutable.block,show entry.body =
      .seq (.atom (.check 0 (.binary .eq (.num 0) (.num 1)))) (.ret 1 none) by core_refl]
    exact ⟨_,.seq .check .ret,by simp [Bridge.holds,Bridge.eval,Bridge.compute]⟩
  obtain ⟨_,ran,no⟩ := failed
  have safe := good.safe 7 (initial [])
  rw [show (Mutable.program ds).lookup 7 = Mutable.function 7 entry by
    simp [Mutable.program,location]] at safe
  exact no (safe adm _ _ _ ran).1

def conflict := replaceMain ((raw.body.getD []).set 2
  ⟨.Call none (.Fn 6) [.Mut ⟨0,[]⟩,.Shared ⟨0,[]⟩] [],2,raw.span⟩)

theorem aliasRejected : Mutable.OpenLoans.decode conflict = none := by core_refl

variable {k : Model} {prelude : List UInt8} {pkg : Published.Package}

theorem rejected (decoded : Decoded pkg bad) : check k prelude pkg ≠ true :=
  incorrect decoded interpretedBad unsound

theorem rejectedAlias (decoded : Decoded pkg conflict) : check k prelude pkg ≠ true :=
  unsupported decoded aliasRejected

#print axioms interpretedBad
#print axioms location
#print axioms generatedBad
#print axioms unsound
#print axioms aliasRejected
#print axioms rejected
#print axioms rejectedAlias
end Negative
end Makoto.S1.CoreVC.Native.OpenLoans
