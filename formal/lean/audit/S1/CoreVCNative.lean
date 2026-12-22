import CoreVCNativeLink
import CoreVCCallStable
import audit.NativeProof.EvidencePreparation
import audit.NativeProof.EvidenceRoundtrip

/-! Native direct evidence discharges the actual raw Core VC obligations.
The inputs include the expected replay base and ordered statement digests.
Their association to a particular release is checked by the outer audit. -/
namespace Makoto.S1.CoreVC.Native
open Bridge NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Require the unprepared rules-2 route, with the canonical typed reader.
The direct replay additionally checks the selector and all identity fields. -/
def original (bytes : Bytes) : Option Cert := do
  let c ← EvidenceRead.read bytes
  guard (EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared = some .original)
  return c

structure Receipt where
  digest : Bytes
  bytes : Bytes

def Receipt.expected (r : Receipt) (base : Bytes) (g : Goal) : Expected :=
  ⟨EvidenceSource.profile4,base,g.id,r.digest⟩

structure Input where
  ctx : Context
  ps : List RawGround.Raw
  claim : RawGround.Raw
  depth : Nat
  hints : Scheduler.Hints
  fuel : Nat
  kernelFuel : Nat

def replay (k : DirectAffineGoal.Kernel) (base : Bytes) (g : Goal) (r : Receipt) (s : Input) :=
  MixedReceipt.replaySource s.ctx.ds s.claim s.ps s.depth s.hints s.fuel k s.kernelFuel
    original (r.expected base g) r.bytes

/-- No caller-supplied validity premise. In addition to the checked native
receipt, require the same declarations, operands and ordered hypotheses. -/
def Certified (k : DirectAffineGoal.Kernel) (base : Bytes) (g : Goal) (r : Receipt) :=
  ∃ s : Input, s.ctx.bs = g.binders ∧ Link s.ctx s.depth .formula g.claim s.claim ∧
    Each (Link s.ctx s.depth .formula) g.hyps s.ps ∧ replay k base g r s = some ()

variable {k : DirectAffineGoal.Kernel} {base : Bytes} {g : Goal} {r : Receipt}
  {gs : List Goal} {rs : List Receipt}

/-- Replay proves the formula under every S1 assignment respecting the original
binder sorts and hypotheses. In particular both Boolean values are covered. -/
theorem Certified.valid (certified : Certified k base g r) : g.valid := by
  obtain ⟨s,bs,claim,hyps,ok⟩ := certified
  intro ρ fit holds
  rw [← bs] at fit
  apply (claim.proposition fit).mpr
  exact MixedReceipt.checked_bytes s.ctx.ds s.claim s.ps s.depth s.hints s.fuel k s.kernelFuel
    original (r.expected base g) r.bytes ok (assignAt s.ctx ρ) (typed s.ctx ρ)
    (premises hyps fit holds)

theorem Certified.identity (certified : Certified k base g r) :
    ∃ c, original r.bytes = some c ∧ c.toExpected = r.expected base g ∧
      r.bytes = EvidenceWire.render c ∧ c.translation = .direct := by
  obtain ⟨s,_,_,_,ok⟩ := certified
  obtain ⟨c,_,_,decoded,fields,canon,sel,_,_⟩ := MixedReceipt.contents
    s.ctx.ds s.claim s.ps s.depth s.hints s.fuel k s.kernelFuel original (r.expected base g) r.bytes ok
  exact ⟨c,decoded,fields,canon,sel⟩

theorem all_valid (certs : Each (Certified k base) gs rs) : Valid gs := by
  induction certs with
  | nil => intro _ h; cases h
  | cons first _ rest => exact valid_cons first.valid rest

theorem false_goal (bad : ¬ g.valid) : ¬ Certified k base g r :=
  fun ok => bad ok.valid

theorem missing (short : rs.length < gs.length) : ¬ Each (Certified k base) gs rs :=
  fun certs => Nat.ne_of_lt short certs.length.symm

theorem trailing (s : Input) :
    replay k base g {r with bytes := r.bytes ++ [32]} s = none :=
  EvidenceRoundtrip.trailing_rejected _ _ _ _ _ _ _ (by decide)

variable {ds : Schema.Program} {n : Nat} {inv : Inventory} {bytes : Windows.CoreBytes.Bytes}

/-- Any successfully projected Core table sharing these release bytes. -/
theorem from_bytes (read : Windows.CoreBytes.Projected bytes Schema.decode ds)
    (ok : CoreVC.accepts ds n inv = true)
    (certs : Each (Certified k base) inv.goals rs) :
    ∀ q, Windows.CoreBytes.Projected bytes Schema.decode q → CoreVC.Checked q n :=
  CoreVC.from_bytes read ok (all_valid certs)

/-- The same evidence path discharges the inventory for ranked call tables. -/
theorem calls_from_bytes {rank : Calls.Rank}
    (read : Windows.CoreBytes.Projected bytes Schema.decode ds)
    (ok : Calls.accepts ds rank n inv = true)
    (certs : Each (Certified k base) inv.goals rs) :
    ∀ q, Windows.CoreBytes.Projected bytes Schema.decode q → Calls.Checked q rank n :=
  Calls.from_bytes read ok (all_valid certs)

#print axioms Certified.valid
#print axioms from_bytes
#print axioms calls_from_bytes
end Makoto.S1.CoreVC.Native
