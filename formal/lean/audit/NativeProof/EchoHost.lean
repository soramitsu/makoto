import audit.NativeProof.EchoTrace

/-! Decode the actual buffer windows of a single connection. Capture the
receive buffer after the call and the send buffer before it. The last call
must be a positive-capacity read returning zero. A stopped write or a read
error can never certify clean EOF. -/
namespace NativeProof.EchoTrace.Host

structure Call where
  handle : Nat
  sending : Bool
  buffer : Bytes
  start : Nat
  requested : Nat
  returned : Int

def window (h : Nat) (c : Call) : Prop :=
  0 < h ∧ c.handle = h ∧ 0 < c.requested ∧
  c.start + c.requested ≤ c.buffer.length ∧
  0 ≤ c.returned ∧ c.returned.toNat ≤ c.requested

instance (h : Nat) (c : Call) : Decidable (window h c) := by
  unfold window
  infer_instance

def transferred (c : Call) : Bytes :=
  (c.buffer.drop c.start).take c.returned.toNat

structure State where
  input : Bytes
  output : Bytes
  pending : Bytes
  rounds : Nat
  valid : Trace input output pending rounds

def start : State := ⟨[], [], [], 0, .start⟩

def step (h : Nat) (s : State) (c : Call) : Option State :=
  let chunk := transferred c
  if valid : window h c ∧ chunk ≠ [] then
    if c.sending then
      if ready : chunk <+: complete s.pending then
        some ⟨s.input, s.output ++ chunk, s.pending.drop chunk.length, s.rounds,
          .sent s.valid valid.2 ready⟩
      else none
    else
      if ok : LF ∉ s.pending ∧ s.rounds < 1000000 ∧
            c.requested ≤ 4096 - s.pending.length ∧ chunk.length ≤ c.requested then
        some ⟨s.input ++ chunk, s.output, s.pending ++ chunk, s.rounds + 1,
          .receive s.valid ok.1 ok.2.1 valid.2 (Nat.le_trans ok.2.2.2 ok.2.2.1)⟩
      else none
  else none

def replay (h : Nat) (calls : List Call) : Option State :=
  calls.foldlM (step h) start

theorem replay_prefix {h : Nat} {calls : List Call} {s : State}
    (_accepted : replay h calls = some s) : s.output <+: complete s.input :=
  sent_prefix s.valid

/-- The peer's byte streams are observed independently. Compare both with
the host windows, including the exact lengths of short reads and writes. -/
def accepts (h : Nat) (calls : List Call) (eof : Call) (input output : Bytes) : Bool :=
  match replay h calls with
  | none => false
  | some s => decide (window h eof ∧ eof.sending = false ∧ eof.returned = 0 ∧
      eof.requested ≤ 4096 - s.pending.length ∧
      LF ∉ s.pending ∧ s.pending.length < 4096 ∧ s.rounds < 1000000 ∧
      input = s.input ∧ output = s.output)

theorem exact {h : Nat} {calls : List Call} {eof : Call} {input output : Bytes}
    (accepted : accepts h calls eof input output = true) :
    output = complete input := by
  unfold accepts at accepted
  split at accepted
  · contradiction
  · rename_i s _
    obtain ⟨_, _, _, _, drained, fits, limit, rfl, rfl⟩ := of_decide_eq_true accepted
    exact exact_echo s.valid ⟨drained, fits, limit⟩

end NativeProof.EchoTrace.Host
