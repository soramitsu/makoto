import Combined
import CombinedPrefix

/-! A byte-level entry point for scalar or mixed ownership packages.
    Select the interpretation using only the decoded program, before
    inspecting receipts. Acceptance of either path gives total safety
    and a completion of each finite prefix on its S1 translation. -/
namespace Makoto.S1.Linear.Combined
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def PrefixTrace (ds : Linear.Table) :=
  ∀ id r s, ds[id]? = some (.routine r) → pre r.fn.base s →
    ∀ t g, Run (OpenBoxes.program ds) (Mutable.block id r.fn) s t .cut g →
      g ∧ ∃ u v h out, Observation.Fills (OpenBoxes.program ds) (Mutable.block id r.fn)
          s t g u (.ret v) h ∧ CompleteTrace ds id r s u v h out ∧ h ∧
        Mutable.post r.fn s u v ∧ ∀ i, out i = none

theorem Verified.prefixes {p : Schema.Program} {ds : Linear.Table}
    (good : Verified p ds) : PrefixTrace ds := by
  intro id r s found domain t g ran
  have result := good.procedures id r s found domain
  have safe := Observation.progress good.correct id s
  rw [OpenBoxes.lookup found] at safe
  obtain ⟨valid,u,v,h,link,truth,post⟩ := safe domain rfl t g ran
  obtain ⟨out,trace⟩ := (result.exactReturn u v h).mp link.observations.2.1
  exact ⟨valid,u,v,h,out,link,trace,truth,post,(result.post u v h out trace).2.2.2⟩

#print axioms Verified.prefixes
end Makoto.S1.Linear.Combined

namespace Makoto.S1.CoreVC.Native.Combined.General
open NativeProof Windows
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def scalar (p : Schema.Program) :=
  (p.fns.drop 5).any fun f => f.locals.any fun d =>
    match d.ty with
    | .Int .U32 => false
    | .Int _ => true
    | _ => false

def dispatch (p : Schema.Program) (n : Nat) (k : OpenLoans.Model) (prelude : List UInt8)
    (pkg : Published.Package) :=
  if scalar p then OpenCore.check (.general n) k prelude pkg else Combined.check k prelude pkg

def inspect (n : Nat) (k : OpenLoans.Model) (prelude : List UInt8)
    (pkg : Published.Package) : Option Bool := do
  let tree ← Verify.parse 256 pkg.core
  let p ← Schema.decode tree
  return decide (CoreBytes.encode 256 tree = some (Verify.packBytes pkg.core)) &&
    dispatch p n k prelude pkg

def check (n : Nat) (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package) :=
  (inspect n k prelude pkg).getD false

def Safe {S V : Type} (p : Program S V) :=
  Makoto.S1.Correct p ∧ Observation.Progress p

def Guarantees (p : Schema.Program) (n : Nat) (k : OpenLoans.Model)
    (prelude : List UInt8) (pkg : Published.Package) :=
  if scalar p then
    OpenCore.Ledger (.general n) k prelude pkg p ∧ OpenCore.Verified p ∧
    ∀ xs, Safe (OpenCore.translate p xs)
  else
    ∃ ds, OpenLoans.Ledger k prelude pkg (ds.map Linear.erase) ∧ Linear.Combined.Verified p ds ∧
      Safe (Linear.OpenBoxes.program ds) ∧ Linear.Combined.PrefixTrace ds

variable {n : Nat} {k : OpenLoans.Model} {prelude : List UInt8}
    {pkg : Published.Package} {p : Schema.Program}

theorem dispatched (ok : check n k prelude pkg = true) :
    ∃ p, OpenLoans.Decoded pkg p ∧ dispatch p n k prelude pkg = true := by
  have yes : inspect n k prelude pkg = some true := by
    unfold check at ok
    cases h : inspect n k prelude pkg <;> simp [h] at ok ⊢
    exact ok
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨tree,_,prog,decoded,bytes,pass⟩ := yes
  exact ⟨prog,⟨256,tree,bytes,decoded⟩,pass⟩

theorem sound (ok : check n k prelude pkg = true) :
    (∃ p, OpenLoans.Decoded pkg p) ∧ ∀ p, OpenLoans.Decoded pkg p →
      Guarantees p n k prelude pkg := by
  obtain ⟨p,read,pass⟩ := dispatched ok
  refine ⟨⟨p,read⟩,?_⟩
  intro q other
  cases read.unique other
  unfold Guarantees
  unfold dispatch at pass
  split <;> rename_i mode
  · rw [if_pos mode] at pass
    obtain ⟨record,good,_⟩ := (OpenCore.sound pass).2 p read
    exact ⟨record,good,fun xs => ⟨good.correct xs,Observation.progress (good.correct xs)⟩⟩
  · rw [if_neg mode] at pass
    obtain ⟨ds,record,good⟩ := (Combined.sound pass).2 p read
    exact ⟨ds,record,good,⟨good.correct,Observation.progress good.correct⟩,good.prefixes⟩

theorem excludes (read : OpenLoans.Decoded pkg p)
    (bad : ¬ Guarantees p n k prelude pkg) : check n k prelude pkg ≠ true :=
  fun ok => bad ((sound ok).2 p read)

#print axioms dispatched
#print axioms sound
#print axioms excludes
end Makoto.S1.CoreVC.Native.Combined.General
