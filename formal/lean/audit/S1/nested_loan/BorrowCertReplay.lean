import BorrowCertKernel
import audit.NativeProof.FieldSliceReceipt
import audit.NativeProof.EvidenceRoundtrip

/-! A leaf in this audit has a verifier-supplied selector, a side condition,
and a fixed list of signed counterexample matrices. A witness supplies no
translation inputs. The two prepared leaves use the existing specialized
field-slice replay, including its ordered premise search. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
open NativeProof EvidenceReplay

structure Leaf where
  selector : EvidenceSource.Selector
  ready : Bool
  width : Nat
  rows : Branches

def original (bytes : Bytes) : Option Cert := do
  let c ← EvidenceRead.read bytes
  guard (EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared = some .original)
  return c

def route : Regenerate Leaf where
  tree := fun _ _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none
  leaf := fun s leaf =>
    if s = leaf.selector ∧ leaf.ready then MixedReceipt.pack leaf.width leaf.rows else none

def replay (leaf : Leaf) (expected : Expected) (bytes : Bytes) :=
  accept original EvidenceWire.canonical route (MixedReceipt.invoke kernel 2048) expected leaf bytes

theorem routed {leaf : Leaf} {c : Cert} {ms : List Matrix} (h : regen route leaf c = some ms) :
    c.translation = leaf.selector ∧ leaf.ready = true ∧
    MixedReceipt.pack leaf.width leaf.rows = some ms := by
  cases tag : EvidenceSource.kind c.translation <;>
    simp only [regen,tag,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := h; cases bad
  case leaf =>
    obtain ⟨_,_,_,_,_,_,last⟩ := h
    split at last
    · rename_i p
      exact ⟨p.1,p.2,last⟩
    · cases last

/-- Recover the precise decoded certificate, caller identity, canonical bytes,
route and successful host calls from the same acceptance event. -/
theorem contents {leaf : Leaf} {expected : Expected} {bytes : Bytes}
    (ok : replay leaf expected bytes = some ()) :
    ∃ c, EvidenceRead.read bytes = some c ∧ c.toExpected = expected ∧
      bytes = EvidenceWire.render c ∧ c.translation = leaf.selector ∧
      c.profile = EvidenceSource.profile4 ∧ c.prepared = false ∧ leaf.ready = true ∧
      MixedReceipt.check kernel 2048 leaf.width leaf.rows c.weights = true := by
  obtain ⟨c,ms,success,canonical,range⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  obtain ⟨sel,ready,packed⟩ := routed success.regenerated
  have decoded := success.decoded
  simp only [original,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at decoded
  obtain ⟨d,read,_,yes,rfl⟩ := decoded
  have chosen : EvidencePreparation.select EvidenceSource.profile4 d.profile d.prepared =
      some .original := by simpa [guard] using yes
  have only := EvidencePreparation.selected EvidenceSource.profile4 d.profile d.prepared
  simp [chosen] at only
  have same : d.profile = EvidenceSource.profile4 ∧ d.prepared = false := by grind
  refine ⟨d,read,success.identity,canonical,sel,same.1,same.2,ready,?_⟩
  unfold MixedReceipt.check
  rw [packed]
  change (!ms.isEmpty && ms.length == d.weights.length &&
    d.weights.all (fun ws => ws.all (fun w => w.toNat < 2^63)) &&
    (ms.zip d.weights).all (fun (m,ws) => MixedReceipt.invoke kernel 2048 m ws)) = true
  simpa using And.intro (And.intro (And.intro success.nonempty success.count) range) success.every

theorem side {leaf : Leaf} {expected : Expected} {bytes : Bytes}
    (ok : replay leaf expected bytes = some ()) : leaf.ready = true := by
  obtain ⟨_,_,_,_,_,_,_,ready,_⟩ := contents ok
  exact ready

theorem refutes {leaf : Leaf} {expected : Expected} {bytes : Bytes}
    (ok : replay leaf expected bytes = some ()) (xs : List Int)
    (width : xs.length = leaf.width) : TranslateRoots.Refutes xs leaf.rows := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := contents ok
  exact DirectAffineGoal.accepted_refutes kernel xs leaf.rows
    (width.symm ▸ MixedReceipt.accepted kernel _ _ _ _ checked)

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
