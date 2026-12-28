import HostRequestProof

/-! The eight ordered H4 tuples and controls for the actual parameter
    positions. The calls below use abstract replies only. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false

/-- The closed contract reader lowers a counted prefix to a subrange.
    The count remains in the tuple when the slice is shorter than it. -/
theorem prefixView (bs : Host.Bytes) (n : Int) :
    HostBuffers.integers (bs.take n.toNat) = Seq.subrange (HostBuffers.integers bs) 0 n := by
  simp [HostBuffers.integers,Seq.subrange,List.map_take]

theorem singleInput {op : HostOp} (h : op = .X25519Public ∨ op = .MlKem768Public)
    (x out : Host.Bytes) (slot : Nat) :
    inputs op [.shared x,.buffer slot out] = [.bytes x] := by
  rcases h with rfl | rfl <;> rfl

theorem twoInputs {op : HostOp} (h : op = .X25519Shared ∨ op = .MlKem768Decap)
    (x y out : Host.Bytes) (slot : Nat) :
    inputs op [.shared x,.shared y,.buffer slot out] = [.bytes x,.bytes y] := by
  rcases h with rfl | rfl <;> rfl

theorem signingInputs (sk msg dst aug out : Host.Bytes) (n : Int) (slot : Nat) :
    inputs .BlsSign [.shared sk,.shared msg,.scalar .Usize n,.shared dst,.shared aug,.buffer slot out] =
      [.bytes sk,.bytes (msg.take n.toNat),.scalar n,.bytes dst,.bytes aug] := rfl

theorem passwordInputs (pw salt out : Host.Bytes) (n memory cost lanes : Int) (slot : Nat) :
    inputs .Argon2id [.shared pw,.scalar .Usize n,.shared salt,.scalar .U32 memory,
      .scalar .U32 cost,.scalar .U32 lanes,.buffer slot out] =
      [.bytes (pw.take n.toNat),.scalar n,.bytes salt,.scalar memory,.scalar cost,.scalar lanes] := rfl

theorem twoPrefixes {op : HostOp} (h : op = .ChachaSeal ∨ op = .ChachaOpen)
    (key nonce aad data out : Host.Bytes) (an n : Int) (slot : Nat) :
    inputs op [.shared key,.shared nonce,.shared aad,.scalar .Usize an,.shared data,.scalar .Usize n,
      .buffer slot out] =
      [.bytes key,.bytes nonce,.bytes (aad.take an.toNat),.scalar an,.bytes (data.take n.toNat),.scalar n] := by
  rcases h with rfl | rfl <;> rfl

/-- Both variable windows use the data count, even when a different
    count is present immediately after the associated data. -/
theorem variableWindows {xs : List Actual} {n : Int} (s : Host.State)
    (slot : xs[5]? = some (.scalar .Usize n)) (fits : Raw.Data.inRange .Usize n = true) :
    Host.bounds (request .ChachaSeal xs) s = (0,n+16) ∧
    Host.bounds (request .ChachaOpen xs) s = (0,n-16) := by
  rw [← (wordExact slot fits).1]
  exact ⟨rfl,rfl⟩

namespace RequestCases

private def transfer (slot : Nat) : List Actual :=
  [.scalar .I64 9,.buffer slot [1,2,3,4,5,6],.scalar .Usize 2,.scalar .Usize 3,.scalar .Usize 77]

/-- Distinguish the starting offset, requested count and file position.
    Recv, likewise, must ignore its deadline in computing the window. -/
theorem positions :
    (request .ReadAt (transfer 0)).start = 2 ∧
    (request .ReadAt (transfer 0)).n = 3 ∧
    (request .Recv ((transfer 0).set 4 (.scalar .U64 55))).n = 3 ∧
    (request .Random [.buffer 7 [1,2,3],.scalar .Usize 1]).n = 1 ∧
    (request .Send [.scalar .I64 8,.shared [1,2,3],.scalar .Usize 1,
      .scalar .Usize 2,.scalar .U64 11]).n = 2 ∧
    (request .Write [.scalar .I64 8,.shared [1,2,3],.scalar .Usize 1,.scalar .Usize 2]).n = 2 := by
  decide +kernel

private def fields (aad data out : Host.Bytes) (an n : Int) (slot : Nat) : List Actual :=
  [.shared [5],.shared [6],.shared aad,.scalar .Usize an,.shared data,.scalar .Usize n,.buffer slot out]

/-- Both tails and the output can change. A used byte, the order of
    counts and a count beyond the available prefix remain observable. -/
theorem controls :
    inputs .ChachaSeal (fields [1,8] [2,3,9] [4] 1 2 9) =
      inputs .ChachaSeal (fields [1,7,6] [2,3] [] 1 2 3) ∧
    inputs .ChachaOpen (fields [1,8] [2,3,9] [4] 1 2 9) ≠
      inputs .ChachaOpen (fields [1,8] [2,4,9] [4] 1 2 9) ∧
    inputs .ChachaSeal (fields [1,8] [2,3,9] [4] 1 2 9) ≠
      inputs .ChachaSeal (fields [1,8] [2,3,9] [4] 2 1 9) ∧
    inputs .ChachaOpen (fields [1] [2] [] 1 2 3) ≠
      inputs .ChachaOpen (fields [1] [2] [] 1 3 3) ∧
    inputs .Argon2id [.shared [1,2],.scalar .Usize 1,.shared [4],.scalar .U32 5,
      .scalar .U32 6,.scalar .U32 7,.buffer 8 []] =
      [.bytes [1],.scalar 1,.bytes [4],.scalar 5,.scalar 6,.scalar 7] := by
  decide +kernel

private def message (tail slot : Nat) (out : Host.Bytes) : List Actual :=
  [.shared [1],.shared [2,3,Fin.ofNat 256 tail],.scalar .Usize 2,.shared [4],.shared [5],.buffer slot out]

/-- A change to the unused tail of the message, the output slot and
    its original contents cannot change the successful write. -/
theorem sameSuccessfulWrite {obs : Host.Observe Inputs} {s t : Host.State} {r u : Host.Reply}
    (one : Host.Admitted obs (request .BlsSign (message 6 1 s.buf)) s r)
    (two : Host.Admitted obs (request .BlsSign (message 7 9 t.buf)) t u)
    (ok : 0 ≤ r.status) (ok' : 0 ≤ u.status) :
    r.written = u.written :=
  sameWrites one two rfl (inputsEq.mp rfl) ok ok'

end RequestCases

#print axioms prefixView
#print axioms singleInput
#print axioms twoInputs
#print axioms signingInputs
#print axioms passwordInputs
#print axioms twoPrefixes
#print axioms variableWindows
#print axioms RequestCases.positions
#print axioms RequestCases.controls
#print axioms RequestCases.sameSuccessfulWrite
end Makoto.S1.HostLive
