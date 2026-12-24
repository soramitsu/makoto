import CoreVCNativeVerifier
import CoreVCNativeOrdered

/-! Start from lists of octets. In particular, an appended zero changes
the release even when the little-endian natural alone stays the same. -/
namespace Makoto.S1.CoreVC.Native.Verify
open Bridge NativeProof EvidenceReplay Windows
set_option autoImplicit false
set_option maxHeartbeats 3000000

def little : List UInt8 → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * little bs

def packBytes (bs : List UInt8) : CoreBytes.Bytes := (bs.length,little bs)

theorem injective {bs cs : List UInt8} (same : packBytes bs = packBytes cs) : bs = cs := by
  induction bs generalizing cs with
  | nil => cases cs <;> first | rfl | simp [packBytes] at same
  | cons b bs ih =>
    cases cs with
    | nil => simp [packBytes] at same
    | cons c cs =>
      obtain ⟨len,word⟩ := Prod.mk.inj same
      rw [little,little] at word
      have heads := congrArg (fun n => n % 256) word
      have hb : b.toNat < 256 := b.toNat_lt
      have hc : c.toNat < 256 := c.toNat_lt
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc] at heads
      cases UInt8.toNat_inj.mp heads
      have tail : little bs = little cs := by omega
      exact congrArg (b :: ·) (ih (Prod.ext (Nat.succ.inj len) tail))

structure Packet where
  core : List UInt8
  rules : Nat
  statements : List (List String)
  base : Bytes
  receipts : List Receipt

def Packet.release (x : Packet) : Release :=
  ⟨packBytes x.core,x.rules,x.statements,x.base,x.receipts⟩

def accepts (k : DirectAffineGoal.Kernel) (m : Mode) (n : Nat) (x : Packet) (w : Proposal) :=
  verify k m n x.release w

variable {k k' : DirectAffineGoal.Kernel} {m : Mode} {n : Nat}
  {x y : Packet} {w w' : Proposal}

/-- One successful check produces an actual decoding, all original
obligations and execution correctness for every decoding. -/
theorem from_octets (ok : accepts k m n x w = true) :
    ∃ p gs, (∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q ↔ q = p) ∧
      m.goals p n = some gs ∧ x.rules = 2 ∧ x.statements = gs.map Goal.lines ∧
      gs.length = x.receipts.length ∧ Valid gs ∧ m.Checked p n := by
  obtain ⟨p,gs,read,regen,rules,lines,valid,_,len,_⟩ := inventory ok
  refine ⟨p,gs,?_,regen,rules,lines,len,valid,(sound ok).2 p read⟩
  intro q
  exact ⟨fun seen => seen.unique read,fun eq => eq.symm ▸ read⟩

theorem changed_core (ok : accepts k m n x w = true) (diff : x.core ≠ y.core) :
    accepts k' m n y w = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  have encoded := (verify_iff.mp ok).1
  have encoded' := (verify_iff.mp other).1
  exact diff (injective (Option.some.inj (encoded.symm.trans encoded')))

/-- Even changing the JSON witness or prefix hints cannot splice a
different statement list or a nontrivial permutation of these payloads
onto the same Core bytes in the same mode and generation budget. -/
theorem same_order (a : accepts k m n x w = true) (b : accepts k' m n y w' = true)
    (same : x.core = y.core)
    (permuted : (x.receipts.map Receipt.bytes).Perm (y.receipts.map Receipt.bytes)) :
    x.statements = y.statements ∧ x.receipts.map Receipt.bytes = y.receipts.map Receipt.bytes := by
  obtain ⟨p,gs,rp,va,_,first⟩ := extract a
  obtain ⟨q,hs,rq,vb,_,second⟩ := extract b
  have core : x.release.core = y.release.core := congrArg packBytes same
  rw [← core] at rq
  cases rp.unique rq
  obtain ⟨ga,fa⟩ := mode_iff.mp va
  obtain ⟨gb,fb⟩ := mode_iff.mp vb
  have hg : gs = hs := Option.some.inj (ga.symm.trans gb)
  subst hs
  refine ⟨?_,permutation fa first second permuted⟩
  simp only [formatted,Bool.and_eq_true,beq_iff_eq] at fa fb
  exact fa.2.trans fb.2.symm

theorem insufficient (bad : x.receipts.length ≠ w.plans.length) : accepts k m n x w = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,_,_,_,_,len,count,_⟩ := inventory ok
  exact bad (count.symm.trans len)

theorem malformed (ok : accepts k m n x w = true) (diff : x.statements ≠ y.statements)
    (same : x.core = y.core) : accepts k' m n y w' = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  obtain ⟨p,gs,left,a,_,lines,_⟩ := from_octets ok
  obtain ⟨q,hs,right,b,_,lines',_⟩ := from_octets other
  rw [← same] at right
  cases (left q).mp ((right q).mpr rfl)
  cases Option.some.inj (a.symm.trans b)
  exact diff (lines.trans lines'.symm)

#print axioms injective
#print axioms from_octets
#print axioms changed_core
#print axioms same_order
#print axioms insufficient
#print axioms malformed

end Makoto.S1.CoreVC.Native.Verify
