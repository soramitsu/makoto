import HostCredentialTyped
import HostEntryStore
import HostTlsRun

/-! Interpret the checked postcondition on the actual output store.
    The exclusive slice has exactly the capacity supplied by the caller. -/
namespace Makoto.S1.HostLive.StaticFlow.Credential
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def verify (p : Schema.Program) :=
  TlsRows.verify p && p.fns[6]?.any fun f =>
    declared f && f.body.any fun code => Sequence.allowance 12 code == 65

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem capacity {p : Schema.Program} {f : Func} {m : Calls.State} {key out : Host.Bytes}
    (ok : declared f = true) (kept : Origin.lengths ⟨f,[encode key,encode out]⟩ p m) :
    (Goal.slot m.live.store 1).children.length = out.length := by
  unfold declared at ok
  obtain ⟨_,_,_,_,sigOK,_,_,loc,_⟩ := decide_eq_true_eq.mp ok
  obtain ⟨d,found,ty⟩ := Option.map_eq_some_iff.mp loc
  have lent : 1 ∈ Calls.mutsOf f := by
    rw [Calls.mutsOf,paramsOf sigOK]
    decide
  obtain ⟨v,at',len⟩ := kept 1 lent d found (by rw [ty]; rfl)
  simpa [Goal.slot,at',Calls.sizes,encode,Value.children] using len

def status (capacity : Nat) : Contract :=
  fun _ _ _ m _ v => (Goal.slot m.live.store 1).children.length = capacity ∧
    ∃ z : Int, v = number z .I64 ∧ (z = -22 ∨ 0 ≤ z ∧ z ≤ (capacity : Int))

def Correct (p : Schema.Program) :=
  ∀ key out : Host.Bytes, key.length < 2^64 → out.length < 2^64 →
    ∀ input obs w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
      (limit = false → 2 ≤ b.depth ∧ 65 ≤ b.steps ∧ 654 ≤ fuel) →
      Machine.VC.satisfies p 6 [encode key,encode out] input obs w b fuel limit (status out.length)

theorem certified {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ TlsRows.Bundle p ∧ Correct p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨rows,caller⟩ := Bool.and_eq_true_iff.mp yes
  have bundle := TlsRows.verified rows
  obtain ⟨f,code,questions,proof⟩ := bundle.caller
  simp only [proof.fn,proof.body,Option.any_some,Bool.and_eq_true,beq_iff_eq] at caller
  have correct := TlsRows.runs bundle proof
  rw [caller.2] at correct
  refine ⟨p,uniqueAt decoded,bundle,?_⟩
  intro key out kb ob input obs w b depth limit fuel time
  -- The recognized clause and its proofs hold under every base interpretation.
  let base : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  letI := HostQuestions.Fixed.extend p obs base
  obtain ⟨typed,requires⟩ := admissible proof.fn caller.1 kb ob
  have safe := correct base obs _ typed requires input w b depth limit fuel time
  have kept := IntegerEntry.lengths proof.selected proof.fn (by simp) typed safe
  apply IntegerEntry.strengthen proof.fn kept
  intro c m u v post has shape
  have same := capacity caller.1 post.2
  refine ⟨same,?_⟩
  rw [← same]
  exact result caller.1 has post.1 shape

#print axioms capacity
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.Credential
