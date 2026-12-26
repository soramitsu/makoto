import HostBuffers

/-! The random host operation writes a prefix. This relates its possible
    replies to the integer lists and guarded splice used in rules version 2.
    It assumes the abstract host contract, with no distribution, progress
    or independence assumption on the bytes. -/
namespace Makoto.S1.GateRandom
open Host
set_option autoImplicit false

variable {X : Type}

def request (n : Nat) (inputs : X) : Call X := ⟨.random,0,n,inputs⟩

export HostBuffers (integers BytesOK)

def WindowOK (xs : List Int) (n : Nat) : Prop :=
  0 ≤ (0 : Int) ∧ 0 ≤ (n : Int) ∧ (n : Int) ≤ Seq.len xs

/-- H2 and H3 for a random reply. The valid branch includes error
    returns. The invalid branch leaves the entire buffer unchanged. -/
structure Facts (old : List Int) (n : Nat) (status : Int) (current written : List Int) : Prop where
  signed : -9223372036854775808 ≤ status ∧ status ≤ 9223372036854775807
  range : (-4095 ≤ status ∧ status ≤ -1) ∨ status = 0
  sameLength : Seq.len current = Seq.len old
  bytes : BytesOK current
  fresh : BytesOK written
  splice : WindowOK old n →
    Seq.len written = (n : Int) - 0 ∧ current = V2.list_splice old 0 n written
  invalid : ¬WindowOK old n → current = old ∧ status < 0
  frame : ∀ i : Int, i < 0 ∨ (n : Int) ≤ i → Seq.get current i = Seq.get old i

variable {n : Nat} {obs : Observe X} {inputs : X} {s : State} {r : Reply}

/-- Use the actual reply as the fresh witness. No call site, input
    length or success hypothesis is required. -/
theorem hostFacts (h : Admitted obs (request n inputs) s r) :
    Facts (integers s.buf) n r.status (integers (applyReply (request n inputs) s r).buf)
      (integers r.written) := by
  have all := HostBuffers.hostFacts h
  exact ⟨all.signed,all.range,all.sameLength,all.bytes,all.fresh,all.splice,all.invalid,all.frame⟩

/-- The facts are exact for the abstract machine. In particular, there
    is no constraint tying a successful reply to a deterministic oracle. -/
theorem exactReply :
    Admitted obs (request n inputs) s r ↔
      Facts (integers s.buf) n r.status (integers (applyReply (request n inputs) s r).buf)
        (integers r.written) := by
  refine ⟨hostFacts,fun h => ?_⟩
  have facts : HostBuffers.Facts obs (request n inputs) (integers s.buf)
      (integers (applyReply (request n inputs) s r).buf) (integers r.written) r.status :=
    ⟨h.signed,h.range,h.sameLength,h.bytes,h.fresh,h.splice,h.invalid,h.frame,
      (by intro eq; cases eq),(by intro eq; cases eq)⟩
  exact ((HostBuffers.exactBuffer (s := s) (r := r)).mp facts).1

/-- The slice length limit follows from the caller's bound. The abstract
    host itself places no machine-sized upper bound on a list. -/
theorem sliceBound (h : Admitted obs (request n inputs) s r)
    (bound : Seq.len (integers s.buf) ≤ 18446744073709551615) :
    let current := integers (applyReply (request n inputs) s r).buf
    0 ≤ Seq.len current ∧ Seq.len current ≤ 18446744073709551615 ∧ BytesOK current :=
  (HostBuffers.hostFacts h).sliceBound bound

/-- With a one-byte buffer, even a failed draw leaves a one-byte buffer. -/
theorem drawLength (h : Admitted obs (request 1 inputs) s r)
    (one : Seq.len (integers s.buf) = 1) :
    Seq.len (integers (applyReply (request 1 inputs) s r).buf) = 1 :=
  (hostFacts h).sameLength.trans one

section Controls

private def sample : Observe Unit := fun _ _ => []
private def start : State := ⟨0,[1,2]⟩

/-- Both possible successes and an error can change the first byte.
    In each case the second byte is protected. -/
theorem changes :
    Admitted sample (request 1 ()) start ⟨0,[3]⟩ ∧
    Admitted sample (request 1 ()) start ⟨0,[4]⟩ ∧
    integers (applyReply (request 1 ()) start ⟨0,[3]⟩).buf = [3,2] ∧
    integers (applyReply (request 1 ()) start ⟨0,[4]⟩).buf = [4,2] ∧
    Admitted sample (request 1 ()) start ⟨-4095,[5]⟩ ∧
    integers (applyReply (request 1 ()) start ⟨-4095,[5]⟩).buf = [5,2] := by
  simp [Admitted,request,start,rangeOK,bounds,shape,endpoints,Inside,deterministic,success,
    applyReply,Host.splice,integers] <;> decide

/-- An oversized request can report an error. The response payload is
    ignored, even if its length equals the requested count. -/
theorem shortBuffer :
    Admitted sample (request 3 ()) start ⟨-1,[3,4,5]⟩ ∧
    integers (applyReply (request 3 ()) start ⟨-1,[3,4,5]⟩).buf = [1,2] ∧
    ¬Admitted sample (request 3 ()) start ⟨0,[3,4,5]⟩ := by
  simp [Admitted,request,start,rangeOK,bounds,shape,endpoints,Inside,deterministic,success,
    applyReply,integers] <;> decide

/-- Check both status boundaries and the exact payload length, including
    a short error reply for a valid request. -/
theorem refused :
    ¬Admitted sample (request 1 ()) start ⟨1,[3]⟩ ∧
    ¬Admitted sample (request 1 ()) start ⟨-4096,[3]⟩ ∧
    ¬Admitted sample (request 1 ()) start ⟨0,[3,4]⟩ ∧
    ¬Admitted sample (request 1 ()) start ⟨-1,[]⟩ := by
  simp [Admitted,request,start,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide

end Controls

#print axioms changes
#print axioms shortBuffer
#print axioms refused
#print axioms sliceBound
#print axioms hostFacts
#print axioms exactReply
#print axioms drawLength
end Makoto.S1.GateRandom
