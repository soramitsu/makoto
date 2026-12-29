import DataErasedPackage

/-! Replay a supplied table against every regenerated obligation. The
    verifier accepts no missing or extra function rows or certificates.
    Each replay rule carries its own proof of validity. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Evidence
open Schema NativeProof
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {α : Type}

def complete (r : Package.Replay α) : List (List α) → Rows → Bool
  | [],[] => true
  | as::rest,(_,gs)::rows => Package.row r as gs && complete r rest rows
  | _,_ => false

def verify (r : Package.Replay α) (bs : List UInt8) (level : Nat → Nat) (fuel : Nat)
    (proofs : List (List α)) : Option Program := do
  let (p,rows) ← assemble (Calls.sureWith true) bs (fun _ => true) level fuel
  guard (wide p = wide (table p))
  guard (complete r proofs rows)
  return p

variable [Meaning] {p : Program} {r : Package.Replay α} {proofs : List (List α)}
    {bs : List UInt8} {level : Nat → Nat} {fuel : Nat} {rows : Rows}

theorem valid (ok : complete r proofs rows = true) : All p rows := by
  induction rows generalizing proofs with
  | nil => intro item mem; contradiction
  | cons row rows ih =>
    obtain ⟨i,gs⟩ := row
    cases proofs with
    | nil => contradiction
    | cons as rest =>
      simp only [complete,Bool.and_eq_true] at ok
      intro item mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Package.valid ok.1
      · exact ih ok.2 item tail

theorem verified (ok : verify r bs level fuel proofs = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Package.Correct p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,same,_,all,rfl⟩ := ok
  exact correctBytes (Calls.sureWithLend true) made same (valid all)

theorem direct {k : DirectAffineGoal.Kernel} {certs : List (List Cert.Certificate)}
    (ok : verify (Package.direct k) bs level fuel certs = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Package.Correct p :=
  verified ok

#print axioms valid
#print axioms verified
#print axioms direct
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Evidence
