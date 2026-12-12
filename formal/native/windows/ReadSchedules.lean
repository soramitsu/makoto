import PairStreams

namespace Windows

inductive ReadEvent where
  | eof
  | byte (b : Fin 256)
  | error (code : Fin (2^32))

def ReadEvent.input : ReadEvent → Input
  | .eof => .eof
  | .byte b => .byte b.val
  | .error e => .error e.val

-- ERROR_HANDLE_EOF and ERROR_BROKEN_PIPE behave like an empty read.
def ReadEvent.value (event : ReadEvent) (fallback : Nat) : Option Nat :=
  match event with
  | .eof => some fallback
  | .byte b => some b.val
  | .error e => if e.val = 38 ∨ e.val = 109 then some fallback else none

-- "read_byte: stdin read failed" followed by a newline.
def readFailure : Observation :=
  ⟨[], 1, [114, 101, 97, 100, 95, 98, 121, 116, 101, 58, 32, 115, 116, 100, 105,
           110, 32, 114, 101, 97, 100, 32, 102, 97, 105, 108, 101, 100, 10], []⟩

-- The symbolic executions normalize operands with %. Every in-range
-- operand is its own representative, including error code zero.
private theorem read_cases (fallback : Nat) (P : Input → Option Nat → Prop)
    (eof : P .eof (some fallback))
    (bytes : ∀ b : Nat, P (.byte (b % 256)) (some (b % 256)))
    (err38 : P (.error 38) (some fallback))
    (err109 : P (.error 109) (some fallback))
    (fatal : ∀ e : Nat, e % 2^32 ≠ 38 → e % 2^32 ≠ 109 → P (.error (e % 2^32)) none)
    (event : ReadEvent) : P event.input (event.value fallback) := by
  cases event with
  | eof => exact eof
  | byte b => simpa only [Nat.mod_eq_of_lt b.isLt] using bytes b.val
  | error e =>
    simp only [ReadEvent.input, ReadEvent.value]
    split
    · rename_i h
      rcases h with h | h
      · rw [h]; exact err38
      · rw [h]; exact err109
    · rename_i h
      have failed := fatal e.val
      rw [Nat.mod_eq_of_lt e.isLt] at failed
      exact failed (fun h' => h (.inl h')) (fun h' => h (.inr h'))

def octetResult (input : Input) : Option Nat → Observation
  | none => readFailure
  | some n => match input with
    | .byte _ => nextByte n
    | _ => ⟨[], n, [], []⟩

theorem octet_all_reads {file : Option Image}
    (eof : Checks file { input := [.eof] } ⟨[], 77, [], []⟩)
    (bytes : ∀ b : Nat, Checks file { input := [.byte (b % 256)] }
      ⟨[], (b % 256 + 1) % 256, [], []⟩)
    (err38 : Checks file { input := [.error 38] } ⟨[], 77, [], []⟩)
    (err109 : Checks file { input := [.error 109] } ⟨[], 77, [], []⟩)
    (fatal : ∀ e : Nat, e % 2^32 ≠ 38 → e % 2^32 ≠ 109 →
      Checks file { input := [.error (e % 2^32)] } readFailure) :
    ∀ first : ReadEvent, ∀ tail : List Input,
      Checks file { input := first.input :: tail } (octetResult first.input (first.value 77)) := by
  intro first tail
  exact (read_cases 77 (fun i v => Checks file { input := [i] } (octetResult i v))
    eof bytes err38 err109 fatal first).append tail

def pairResult (x : Nat) : Option Nat → Observation
  | none => readFailure
  | some y => ⟨[], (x + 256 - y) % 256, [], []⟩

def PairSecond (file : Option Image) (first : Input) (x : Nat) : Prop :=
  ∀ second : ReadEvent,
    Checks file { input := [first, second.input] } (pairResult x (second.value 7))

theorem pair_second {file : Option Image} {first : Input} {x : Nat}
    (eof : Checks file { input := [first, .eof] } ⟨[], (x + 256 - 7) % 256, [], []⟩)
    (bytes : ∀ y : Nat, Checks file { input := [first, .byte (y % 256)] }
      ⟨[], (x + 256 - y % 256) % 256, [], []⟩)
    (err38 : Checks file { input := [first, .error 38] } ⟨[], (x + 256 - 7) % 256, [], []⟩)
    (err109 : Checks file { input := [first, .error 109] } ⟨[], (x + 256 - 7) % 256, [], []⟩)
    (fatal : ∀ e : Nat, e % 2^32 ≠ 38 → e % 2^32 ≠ 109 →
      Checks file { input := [first, .error (e % 2^32)] } readFailure) :
    PairSecond file first x :=
  read_cases 7 (fun i v => Checks file { input := [first, i] } (pairResult x v))
    eof bytes err38 err109 fatal

-- A failed first read needs no second event. In either branch the
-- remaining tape is unrestricted, even if it includes further errors.
def PairAfterFirst (file : Option Image) (first : Input) : Option Nat → Prop
  | none => ∀ tail : List Input, Checks file { input := first :: tail } readFailure
  | some x => ∀ second : ReadEvent, ∀ tail : List Input,
      Checks file { input := first :: second.input :: tail } (pairResult x (second.value 7))

def PairReads (file : Option Image) (first : ReadEvent) : Prop :=
  PairAfterFirst file first.input (first.value 23)

theorem pair_all_reads {file : Option Image}
    (eof : PairSecond file .eof 23)
    (bytes : ∀ x : Nat, PairSecond file (.byte (x % 256)) (x % 256))
    (err38 : PairSecond file (.error 38) 23)
    (err109 : PairSecond file (.error 109) 23)
    (fatal : ∀ e : Nat, e % 2^32 ≠ 38 → e % 2^32 ≠ 109 →
      Checks file { input := [.error (e % 2^32)] } readFailure) :
    ∀ first : ReadEvent, PairReads file first := by
  have extend {i : Input} {x : Nat} (h : PairSecond file i x) : PairAfterFirst file i (some x) :=
    fun second tail => (h second).append tail
  exact read_cases 23 (PairAfterFirst file) (extend eof) (fun x => extend (bytes x))
    (extend err38) (extend err109) (fun e a b tail => (fatal e a b).append tail)

end Windows
