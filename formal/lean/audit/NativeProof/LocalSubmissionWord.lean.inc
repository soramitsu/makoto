import LocalSubmissionRead

/-!
The parser stores one submission in a numeral. Recover its route,
length, final LF flag and every byte, including trailing zero bytes.
-/
namespace NativeProof.LocalSubmissionWord
open LocalSubmissionRead (route width ending payload)
open LocalWireBytes (pack unpack)

structure Fields where
  code : Nat
  tag : Nat
  handle : Nat
  size : Nat
  lf : Nat
  data : List Nat

structure Fields.Valid (f : Fields) : Prop where
  code : f.code < 4
  tag : f.tag < 256
  handle : f.handle < 256
  size : f.size = f.data.length
  limit : f.size ≤ 4096
  lf : f.lf = if f.data.getLast? == some 10 then 1 else 0
  bytes : ∀ b ∈ f.data, b < 256

def word (f : Fields) :=
  f.code + 4*(f.tag + 256*f.handle) + 262144*(f.size + 8192*(f.lf + 2*pack f.data))

theorem recover {f : Fields} (ok : f.Valid) :
    route (word f) = f.code + 4*(f.tag + 256*f.handle) ∧
    width (word f) = f.data.length ∧ ending (word f) = f.lf ∧
    payload (word f) = pack f.data ∧ unpack (payload (word f)) = f.data := by
  obtain ⟨code, tag, handle, size, limit, lf, bytes⟩ := ok
  have bit : f.lf < 2 := by split at lf <;> omega
  have data : payload (word f) = pack f.data := by unfold payload word; omega
  refine ⟨?_, ?_, ?_, data, by rw [data, LocalWireBytes.recover bytes]⟩
  · unfold route word; omega
  · unfold width word; omega
  · unfold ending word; omega

def fields (n : Nat) : Fields :=
  ⟨route n % 4, route n / 4 % 256, route n / 1024, width n, ending n, unpack (payload n)⟩

theorem roundtrip {f : Fields} (ok : f.Valid) : fields (word f) = f := by
  obtain ⟨r, w, e, _, d⟩ := recover ok
  have code := ok.code
  have tag := ok.tag
  rw [fields, r, w, ← ok.size, e, d]
  congr 1 <;> omega

theorem injective {f g : Fields} (a : f.Valid) (b : g.Valid)
    (eq : word f = word g) : f = g := by
  exact (roundtrip a).symm.trans ((congrArg fields eq).trans (roundtrip b))

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``roundtrip
  checkNativeProofAxioms ``injective

end NativeProof.LocalSubmissionWord
