import AggregateBoundary
import CounterMatrixPacket

/-! The route is fixed before any release or arithmetic data is read.
    The two domains are disjoint, and every previously accepted package
    remains accepted with its original interpretation. -/
namespace Makoto.S1.CoreVC.Native.Unified
open NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def mixed (n : Nat) (core : List UInt8) := (Counter.decode n core).isSome

def check (n : Nat) (k : OpenLoans.Model) (prelude : List UInt8) (pkg : Published.Package) :=
  if mixed n pkg.core then Counter.Matrices.Packet.check n prelude pkg
  else Extended.check n k prelude pkg

def MixedResult (p : Schema.Program) (n : Nat) (prelude : List UInt8)
    (pkg : Published.Package) :=
  ∃ h gs ms, Counter.Checked p n h ∧
    Counter.Goals.read n pkg.core = some gs ∧ Counter.Goals.Derived p n gs ∧
    gs.mapM Counter.Matrices.Packet.generate = some ms ∧
    Counter.Packet.Ledger prelude pkg (Counter.Goals.inputs gs ms) p ∧
    ∀ (i : Nat) g, gs[i]? = some g → Counter.Matrices.Packet.Conclusion g

def Guarantees (p : Schema.Program) (n : Nat) (k : OpenLoans.Model)
    (prelude : List UInt8) (pkg : Published.Package) :=
  if mixed n pkg.core then MixedResult p n prelude pkg else Extended.Guarantees p n k prelude pkg

variable {n : Nat} {k : OpenLoans.Model} {prelude : List UInt8} {pkg : Published.Package}
    {p : Schema.Program}

theorem selects (ok : Counter.Matrices.Packet.check n prelude pkg = true) :
    mixed n pkg.core = true := by
  obtain ⟨_,_,_,_,_,_,read,_⟩ := Counter.Matrices.Packet.sound ok
  simp only [Counter.Goals.read,Counter.Goals.generate,Option.bind_eq_bind,
    Option.bind_eq_some_iff] at read
  obtain ⟨t,parsed,prog,seen,u,canon,h,shape,_⟩ := read
  apply Option.isSome_iff_exists.mpr
  refine ⟨h,?_⟩
  simp only [Counter.decode,Option.bind_eq_bind,Option.bind_eq_some_iff]
  exact ⟨t,parsed,prog,seen,u,canon,shape⟩

theorem excluded (branch : mixed n pkg.core = true) (budget : Nat)
    (k : OpenLoans.Model) (prelude : List UInt8) :
    Extended.check budget k prelude pkg = false := by
  obtain ⟨h,seen⟩ := Option.isSome_iff_exists.mp branch
  obtain ⟨⟨p,source⟩,all⟩ := Counter.execution seen
  have proof := all p source
  have aggregate : Extended.aggregates p = true := by
    unfold Extended.aggregates
    rw [proof.typed]
    rfl
  obtain ⟨f,_,_,_,found,_,_,_,supports,_⟩ := proof.decoded
  have count : Counter.Read.countType f = true := by
    simp only [Counter.Read.supports,Bool.and_eq_true] at supports
    exact supports.1.1.1.1.2
  have ret : f.ret = .Int .U16 := by
    unfold Counter.Read.countType at count
    have gate := (Bool.and_eq_true_iff.mp count).2
    split at gate <;> first | contradiction | assumption
  have bad : Aggregate.user f = false := by simp [Aggregate.user,ret]
  exact Extended.unsupported source aggregate (i := 9) (by decide) found bad budget k prelude

theorem exactUnion :
    check n k prelude pkg = true ↔
      Extended.check n k prelude pkg = true ∨ Counter.Matrices.Packet.check n prelude pkg = true := by
  unfold check
  split <;> rename_i branch
  · simp [excluded branch n k prelude]
  · have rejected := mt (selects (prelude := prelude)) branch
    simp [rejected]

theorem sound (ok : check n k prelude pkg = true) :
    ∃ p, (∀ q, OpenLoans.Decoded pkg q ↔ q = p) ∧ Guarantees p n k prelude pkg := by
  unfold check at ok
  split at ok <;> rename_i branch
  · obtain ⟨p,h,gs,ms,unique,proof⟩ := Counter.Matrices.Packet.sound ok
    refine ⟨p,unique,?_⟩
    rw [Guarantees,if_pos branch]
    exact ⟨h,gs,ms,proof⟩
  · obtain ⟨⟨p,read⟩,all⟩ := Extended.sound ok
    refine ⟨p,fun q => ⟨fun other => other.unique read,?_⟩,?_⟩
    · rintro rfl
      exact read
    · rw [Guarantees,if_neg branch]
      exact all p read

theorem excludes (read : OpenLoans.Decoded pkg p)
    (bad : ¬ Guarantees p n k prelude pkg) : check n k prelude pkg ≠ true := by
  intro ok
  obtain ⟨_,unique,proof⟩ := sound ok
  cases (unique p).mp read
  exact bad proof

#print axioms selects
#print axioms excluded
#print axioms exactUnion
#print axioms sound
#print axioms excludes
end Makoto.S1.CoreVC.Native.Unified
