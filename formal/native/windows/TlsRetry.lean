import Tls

/-!
The interval starts at ERR_clear_error after successful setup. Its exit
is the join before server cleanup. Each block below pairs the instructions
and COFF call site with an interpretation of its effects on the live state.
We compute the branch targets from the encoded displacements. The block
interpretations are checked against the Windows decoders in TlsMachine.
The call ABI and entry register assignment remain assumptions.
The Python test checks both encodings against the COFF validator.
-/
namespace Windows.Tls.Retry

inductive Arch where | x64 | arm
inductive Op where
  | dispatch | accept | connect | test | classify | wait | failed | reject | success

structure Block where
  size : Nat
  bytes : Nat  -- in file order, first byte most significant
  op : Op
  reloc : Option (Nat × String)

def blocks : Arch → List Block
  | .x64 => [
    ⟨14, 0xe800000000488bcf4183ff037507, .dispatch, some (1, "ERR_clear_error")⟩,
    ⟨7, 0xe800000000eb05, .accept, some (1, "SSL_accept")⟩,
    ⟨5, 0xe800000000, .connect, some (1, "SSL_connect")⟩,
    ⟨5, 0x83f8017438, .test, none⟩,
    ⟨18, 0x8bd0488bcfe8000000008d48fe83f901771d, .classify, some (6, "SSL_get_error")⟩,
    ⟨27, 0x83f8038bd54c8bc6498bce0f94c2e800000000488bd84885c074b4, .wait, some (15, "mk_tls_wait")⟩,
    ⟨2, 0xeb0c, .failed, none⟩,
    ⟨9, 0x48c7c3b9ffffffeb03, .reject, none⟩,
    ⟨3, 0x488bdd, .success, none⟩]
  | .arm => [
    ⟨16, 0x000000949f0e0071e00313aa61000054, .dispatch, some (0, "ERR_clear_error")⟩,
    ⟨8, 0x0000009402000014, .accept, some (0, "SSL_accept")⟩,
    ⟨4, 0x00000094, .connect, some (0, "SSL_connect")⟩,
    ⟨8, 0x1f04007120020054, .test, none⟩,
    ⟨24, 0xe103002ae00313aa00000094080800511f05007128010054, .classify, some (8, "SSL_get_error")⟩,
    ⟨24, 0x1f0c0071e1179f1ae20318aae00315aa0000009480fdffb4, .wait, some (16, "mk_tls_wait")⟩,
    ⟨8, 0xf80300aa04000014, .failed, none⟩,
    ⟨8, 0xd808809202000014, .reject, none⟩,
    ⟨4, 0x180080d2, .success, none⟩]

def encode (a : Arch) : Nat × Nat × List (Nat × String) :=
  (blocks a).foldl (fun (pc, text, calls) b =>
    (pc + b.size, text * 256^b.size + b.bytes,
     calls ++ b.reloc.toList.map (fun (off, name) => (pc + off, name)))) (0, 0, [])

def fetch (pc : Nat) : List Block → Option Block
  | [] => none
  | b :: rest =>
    if pc = 0 then some b else if pc < b.size then none else fetch (pc - b.size) rest

-- The x64 jumps end in rel8. ARM64 B uses imm26 and B.cond / CBZ
-- use imm19. Both are relative to the branch itself, in words.
def destination (a : Arch) (next : Nat) (b : Block) : Int :=
  match a with
  | .x64 => next + (BitVec.ofNat 8 b.bytes).toInt
  | .arm =>
    let x := b.bytes
    let w := x / 2^24 % 256 + x / 2^16 % 256 * 256 + x / 256 % 256 * 2^16 + x % 256 * 2^24
    let delta := if w / 2^26 = 5 then (BitVec.ofNat 26 w).toInt else (BitVec.ofNat 19 (w / 32)).toInt
    (next : Int) - 4 + 4 * delta

abbrev Word := BitVec 64

-- x64 R15D, RDI, R14, RSI (RBP is zero) or ARM64 W20, X19, X21, X24.
-- Each external call preserves the nonvolatile registers. ARM64 only
-- overwrites X24 on exit. The scratch registers are dead on re-entry.
structure Live where
  role : Role
  channel : Word
  owner : Word
  deadline : Word

structure Response where
  rc : BitVec 32
  error : BitVec 32
  waited : Word
  facts : Facts

inductive Event where
  | clear
  | handshake (server : Bool) (channel : Word)
  | classify (channel : Word) (rc : BitVec 32)
  | wait (owner : Word) (writing : Bool) (deadline : Word)

inductive Stop where
  | invalid
  | retry
  | done (status : Word)

abbrev Trace := List Event × Stop

-- Evaluate one pass, stopping at the back edge or the cleanup join.
def walk (a : Arch) (s : Live) (r : Response) : Nat → Nat → List Event → Trace
  | 0, _, es => (es, .invalid)
  | n+1, pc, es =>
    match fetch pc (blocks a) with
    | none => (es, .invalid)
    | some b =>
      let next := pc + b.size
      let target := destination a next b
      let jump := fun events =>
        if target < 0 then (events, Stop.invalid) else walk a s r n target.toNat events
      let finish := fun (atPc : Int) status =>
        (es, if atPc = (encode a).1 then Stop.done status else .invalid)
      match b.op with
      | .dispatch =>
        if s.role = .server then walk a s r n next (es ++ [.clear]) else jump (es ++ [.clear])
      | .accept => jump (es ++ [.handshake true s.channel])
      | .connect => walk a s r n next (es ++ [.handshake false s.channel])
      | .test => if r.rc = 1 then jump es else walk a s r n next es
      | .classify =>
        let es := es ++ [.classify s.channel r.rc]
        if 1 < r.error - 2 then jump es else walk a s r n next es
      | .wait =>
        let es := es ++ [.wait s.owner (decide (r.error = 3)) s.deadline]
        if r.waited = 0 then (es, if target = 0 then .retry else .invalid)
        else walk a s r n next es
      | .failed => finish target r.waited
      | .reject => finish target (-71)
      | .success => finish next 0

def expected (s : Live) (r : Response) : Trace :=
  let es := [Event.clear, .handshake (decide (s.role = .server)) s.channel]
  if r.rc = 1 then (es, .done 0) else
  let es := es ++ [.classify s.channel r.rc]
  if r.error ≠ 2 ∧ r.error ≠ 3 then (es, .done (-71)) else
  let es := es ++ [.wait s.owner (decide (r.error = 3)) s.deadline]
  if r.waited = 0 then (es, .retry) else (es, .done r.waited)

theorem want (e : BitVec 32) : 1 < e - 2 ↔ e ≠ 2 ∧ e ≠ 3 := by
  have := e.isLt
  have eq (v : BitVec 32) : e = v ↔ e.toNat = v.toNat :=
    ⟨fun h => by rw [h], BitVec.eq_of_toNat_eq⟩
  simp only [BitVec.lt_def, BitVec.toNat_sub, ne_eq, eq]
  change 1 < (4294967294 + e.toNat) % 4294967296 ↔ ¬ e.toNat = 2 ∧ ¬ e.toNat = 3
  omega

theorem step (a : Arch) (s : Live) (r : Response) :
    walk a s r 6 0 [] = expected s r := by
  unfold expected
  simp only [← want]
  obtain ⟨role, channel, owner, deadline⟩ := s
  cases a <;> cases role <;> rfl

-- The exact register at the cleanup join is distinct from the status
-- after the admission decision. In particular a provider success may
-- reach cleanup with zero and still yield a closed connection.
structure Outcome where
  events : List Event
  exitCode : Option Word
  status : Option Status

-- Only an observed back edge consumes another response.
def history (one : Response → Trace) (role : Role) : List Response → Outcome
  | [] => ⟨[], none, some .pending⟩
  | r :: rest =>
    let (es, stop) := one r
    match stop with
    | .invalid => ⟨es, none, none⟩
    | .retry =>
      let tail := history one role rest
      {tail with events := es ++ tail.events}
    | .done status =>
      ⟨es, some status, some (if status = 0 ∧ admit role r.facts then .active else .closed)⟩

def reply (r : Response) : Reply :=
  if r.rc = 1 then .finished r.facts
  else if r.error = 2 ∨ r.error = 3 then .wait (decide (r.waited = 0))
  else .error

theorem projection (s : Live) (rs : List Response) :
    (history (expected s) s.role rs).status = some (run s.role (rs.map reply)) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    by_cases ok : r.rc = 1
    · simp [history, expected, reply, run, ok]
    by_cases need : r.error = 2 ∨ r.error = 3
    · have h : ¬ (r.error ≠ 2 ∧ r.error ≠ 3) := fun n => (not_or.mpr n) need
      by_cases ready : r.waited = 0#64 <;>
        simp only [history, expected, List.map_cons, reply, if_neg ok, if_pos need, if_neg h] <;>
        simp [ready, run, ih]
    · have h := not_or.mp need
      simp only [history, expected, List.map_cons, reply, if_neg ok, if_neg need, if_pos h]
      rfl

-- An arbitrary number of ready waits preserves all 64 bits of a final
-- cancellation or timeout. Later responses cannot change the result.
theorem terminal_code (a : Arch) (s : Live) (before : List Response) (last : Response)
    (after : List Response) (ready : ∀ r ∈ before, reply r = .wait true)
    (terminal : reply last ≠ .wait true) :
    (history (fun r => walk a s r 6 0 []) s.role (before ++ last :: after)).exitCode =
      some (if last.rc = 1 then 0 else
        if last.error = 2 ∨ last.error = 3 then last.waited else -71) := by
  simp only [step]
  induction before with
  | nil =>
    by_cases ok : last.rc = 1
    · simp [history, expected, ok]
    by_cases need : last.error = 2 ∨ last.error = 3
    · have h : ¬ (last.error ≠ 2 ∧ last.error ≠ 3) := fun n => (not_or.mpr n) need
      have failed : last.waited ≠ 0 := by
        intro zero
        exact terminal (by simp only [reply, if_neg ok, if_pos need, zero]; rfl)
      simp only [List.nil_append, history, expected, if_neg ok, if_neg h, if_neg failed, if_pos need]
    · simp only [List.nil_append, history, expected, if_neg ok, if_neg need, if_pos (not_or.mp need)]
  | cons r rest ih =>
    obtain ⟨first, remaining⟩ := List.forall_mem_cons.mp ready
    have rc : r.rc ≠ 1 := by intro eq; simp [reply, eq] at first
    have need : r.error = 2 ∨ r.error = 3 := by
      apply Decidable.byContradiction
      intro no
      simp only [reply, if_neg rc, if_neg no] at first
      contradiction
    have waited : r.waited = 0 := by
      simp only [reply, if_neg rc, if_pos need] at first
      exact of_decide_eq_true (Reply.wait.inj first)
    have h : ¬ (r.error ≠ 2 ∧ r.error ≠ 3) := fun n => (not_or.mpr n) need
    simp only [List.cons_append, history, expected, if_neg rc, if_neg h, if_pos waited]
    exact ih remaining

theorem correspondence (a : Arch) (s : Live) (rs : List Response) :
    let observed := history (fun r => walk a s r 6 0 []) s.role rs
    observed = history (expected s) s.role rs ∧
      observed.status = some (run s.role (rs.map reply)) := by
  simp only [step, projection, and_self]

end Windows.Tls.Retry
