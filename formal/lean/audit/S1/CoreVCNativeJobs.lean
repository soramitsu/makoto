import CoreVCNativeLower

/-! Execute the mixed scalar rules on a complete ordered series of
receipts. Hints are finite choices of where to attempt early replay.
The only source of terms and declarations is the regenerated goal. -/
namespace Makoto.S1.CoreVC.Native.Verify
open Bridge NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxHeartbeats 2500000

structure Plan where
  ids : List Nat
  depth : Nat
  stop : Option Nat
  fuel : Nat
  kernelFuel : Nat

def Plan.hints (p : Plan) : Scheduler.Hints :=
  match p.stop with
  | none => ⟨fun _ => false, fun _ _ => false, fun _ => false⟩
  | some n => ⟨fun ms => ms.length == n, fun _ _ => false, fun _ => false⟩

def compile (p : Plan) (g : Goal) : Option Input := do
  let c ← Lower.context g.binders p.ids
  let a ← Lower.formula c p.depth g.claim
  let ps ← Lower.hypotheses c p.depth g.hyps
  return ⟨c,ps.val,a.val,p.depth,p.hints,p.fuel,p.kernelFuel⟩

def one (k : DirectAffineGoal.Kernel) (base : Bytes) (g : Goal) (r : Receipt) (p : Plan) :=
  ((compile p g).bind (replay k base g r)).isSome

/-- Check three lists together. Even an otherwise valid prefix fails if
a plan, a receipt or a goal is left over. -/
def series (k : DirectAffineGoal.Kernel) (base : Bytes) :
    List Goal → List Receipt → List Plan → Bool
  | [], [], [] => true
  | g::gs, r::rs, p::ps => one k base g r p && series k base gs rs ps
  | _, _, _ => false

variable {k : DirectAffineGoal.Kernel} {base : Bytes} {g : Goal} {r : Receipt}
  {p : Plan} {s : Input} {gs : List Goal} {rs : List Receipt} {ps : List Plan}

theorem generated (ok : compile p g = some s) :
    s.ctx.bs = g.binders ∧ s.ctx.ds = Lower.declarations g.binders p.ids ∧
    Link s.ctx s.depth .formula g.claim s.claim ∧
    Each (Link s.ctx s.depth .formula) g.hyps s.ps := by
  simp only [compile,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨c,seen,a,_,hs,_,rfl⟩ := ok
  exact ⟨(Lower.context_success _ _ seen).1,(Lower.context_success _ _ seen).2,
    a.property,hs.property⟩

theorem one_iff : one k base g r p = true ↔
    ∃ s, compile p g = some s ∧ replay k base g r s = some () := by
  simp only [one,Option.isSome_iff_exists,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,s,seen,ran⟩
    exact ⟨s,seen,ran⟩
  · rintro ⟨s,seen,ran⟩
    exact ⟨(),s,seen,ran⟩

theorem certified (ok : one k base g r p = true) : Certified k base g r := by
  obtain ⟨s,seen,ran⟩ := one_iff.mp ok
  obtain ⟨decls,_,a,hs⟩ := generated seen
  exact ⟨s,decls,a,hs,ran⟩

theorem complete_list (ok : series k base gs rs ps = true) :
    gs.length = ps.length ∧ Each (Certified k base) gs rs := by
  induction gs generalizing rs ps with
  | nil =>
    cases rs <;> cases ps <;> try contradiction
    exact ⟨rfl,.nil⟩
  | cons g gs ih =>
    cases rs <;> cases ps <;> try contradiction
    rw [series,Bool.and_eq_true] at ok
    obtain ⟨len,tail⟩ := ih ok.2
    exact ⟨congrArg Nat.succ len,.cons (certified ok.1) tail⟩

theorem different_lengths (bad : gs.length ≠ rs.length ∨ gs.length ≠ ps.length) :
    series k base gs rs ps = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨len,all⟩ := complete_list ok
  exact bad.elim (fun ne => ne all.length) (fun ne => ne len)

theorem trailing (k : DirectAffineGoal.Kernel) (base : Bytes) (g : Goal)
    (r : Receipt) (p : Plan) :
    one k base g {r with bytes := r.bytes ++ [32]} p = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨s,_,ran⟩ := one_iff.mp ok
  rw [Native.trailing s] at ran
  contradiction

theorem false_claim (bad : ¬ g.valid) : one k base g r p = false :=
  Bool.eq_false_iff.mpr fun ok => bad (certified ok).valid

#print axioms generated
#print axioms one_iff
#print axioms certified
#print axioms complete_list
#print axioms different_lengths
#print axioms trailing
#print axioms false_claim

end Makoto.S1.CoreVC.Native.Verify
