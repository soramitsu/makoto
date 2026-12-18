import LocalWire
import LocalSequence
import LocalTrace

/-!
Follow the combined timeline, consuming the exact process-local data of
each sample, header write, move and free. A missing or leftover operand
invalidates the whole call, including cleanup after the last return.
-/
namespace NativeProof.LocalWireTransfer
open LocalWire (Row Rows)
open LocalWire.Atom (tag num image)
open LocalTimeline (Mark Line)
open LocalPorts (Samples Data)

def record (letter row tick : Nat) (args : Row) : Row :=
  tag letter :: num row :: num tick :: args

def picture (xs : List HeaderWords.Value) :=
  image (xs.flatMap fun x => TableABI.pack x.ptr x.len x.cap)

def descriptors (xs : List Nat) := image (xs.flatMap (TableABI.word 24))

structure Pending where
  samples : Samples
  moves : Data
  writes : List HeaderTrace.Write
  frees : List ReleaseSite.Sample
  ordinal : Nat
  completed : Nat

def done (s : Pending) :=
  s.samples.isEmpty && s.moves.isEmpty && s.writes.isEmpty && s.frees.isEmpty

-- These counters are computed from the prefix, before consuming a
-- sample or write. Empty transfers still advance both counters.
def outer (s : Pending) := {s with ordinal := s.ordinal + 1}

def headerOK (vs : List HeaderWords.Value) :=
  vs.length == 4 && vs.all fun v => v.ptr < 2^64 && v.len < 2^64 && v.cap < 2^64

def wordsOK (ws : List Nat) := ws.all fun x => decide (x < 2^192)

def next (row : Nat) (h : HeaderTrace.Capture) (s : Pending) (m : Mark) :
    Option (Row × Pending) := do
  let t := m.1
  let emit := fun b args => record b row t args
  match m.2 with
  | .branch i b => return (emit 71 [num i, num b], s)
  | .test i a b result => return (emit 68 [num i, num a, num b, num result], s)
  | .sample i =>
    let a ← s.samples.head?
    guard (a.site == i && a.tick == t && a.ordinal == s.ordinal && wordsOK a.words)
    return (emit 76 [num i, num a.addr, num (24*a.words.length), descriptors a.words],
            {s with samples := s.samples.tail})
  | .outer 66 0 =>
    guard (t == h.start && headerOK h.before)
    return (emit 66 [num h.table, picture h.before], outer s)
  | .outer 69 0 =>
    guard (t == h.finish && headerOK h.after)
    return (emit 69 [num h.table, picture h.after], outer s)
  | .outer 83 0 => return (emit 83 [], outer s)
  | .outer 87 i =>
    let w ← s.writes.head?
    guard (w.site == i && w.tick == t && w.completed == s.completed)
    return (emit 87 [num i, num w.addr, num w.value, num w.ok], {outer s with writes := s.writes.tail})
  | .outer 84 i =>
    let a ← s.moves.head?
    guard (a.kind == i && a.tick == t && a.width == 24*a.input.length &&
           a.width == 24*a.output.length && wordsOK a.input && wordsOK a.output)
    return (emit 84 [num i, num a.src, num a.width, descriptors a.input,
            num a.dst, descriptors a.output],
            {outer s with moves := s.moves.tail, completed := s.completed + 1})
  | .outer 70 i =>
    let a ← s.frees.head?
    guard (a.site == i && a.tick == t)
    return (emit 70 [num i, num a.ptr, num a.size, num a.align], {outer s with frees := s.frees.tail})
  | _ => none

def walk (row : Nat) (h : HeaderTrace.Capture) : Pending → Line → Option Rows
  | s, [] => if done s then some [] else none
  | s, m :: ms => do
    let (r, rest) ← next row h s m
    return r :: (← walk row h rest ms)

theorem count {n : Nat} {h : HeaderTrace.Capture} {p : Pending} {ms : Line} {rs : Rows}
    (ok : walk n h p ms = some rs) : rs.length = ms.length := by
  induction ms generalizing p rs with
  | nil =>
    rw [walk] at ok
    split at ok
    · exact congrArg List.length (Option.some.inj ok).symm
    · contradiction
  | cons m ms ih =>
    rw [walk] at ok
    cases e : next n h p m with
    | none => simp [e] at ok
    | some pair =>
      cases w : walk n h pair.2 ms with
      | none => simp [e, w] at ok
      | some tail =>
        simp [e, w] at ok
        rw [← ok, List.length_cons, ih w, List.length_cons]

def shared (row : Nat) : LocalTimeline.Rows → LocalPhase.Rows → List HeaderTrace.Capture →
    List Samples → List Data → List (List ReleaseSite.Sample) → Option Rows
  | [last], [], [], [], [], [fs] => walk row ⟨0,0,[],[],0,[]⟩ ⟨[],[],[],fs,0,0⟩ last
  | ms :: rest, ps :: more, h :: hs, xs :: ls, ops :: ts, fs :: frees => do
    guard (LocalPhase.clean ps)
    let us := ps.map fun (_, t, b) => record 85 row t [tag b]
    let call ← walk row h ⟨xs,ops,h.writes,fs,0,0⟩ ms
    let later ← shared (row+1) rest more hs ls ts frees
    return us ++ call ++ later
  | _, _, _, _, _, _ => none

def transfer := shared 1 LocalTimeline.schedule LocalPhase.expected

theorem controls :
    let h : HeaderTrace.Capture := ⟨0,0,[],[],0,[]⟩
    let p : Pending := ⟨[],[],[],[⟨0,1,16,3,1⟩],0,0⟩
    (walk 36 h p []).isNone = true ∧
    (walk 36 h p [(1,.outer 70 1)]).isNone = true ∧
    (walk 36 h p [(0,.outer 70 0)]).isNone = true ∧
    (walk 36 h p [(0,.outer 70 1), (1,.outer 70 1)]).isNone = true ∧
    (walk 36 h p [(0,.outer 70 1)]).isSome = true := by decide +kernel

theorem ordinals :
    let h : HeaderTrace.Capture := ⟨0,0,[],[],0,[]⟩
    let p := fun i j x => Pending.mk [⟨1,0,i,64,[x]⟩] [⟨4,0,16,24,0,[],[]⟩]
      [⟨3,0,j,32,0,0⟩] [] 0 0
    let test := fun i j x => (walk 1 h (p i j x)
      [(0,.outer 83 0), (0,.outer 84 4), (0,.sample 1), (0,.outer 87 3)]).isSome
    test 2 1 0 = true ∧ test 1 1 0 = false ∧ test 2 0 0 = false ∧ test 2 1 (2^192) = false := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``ordinals
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``controls

end NativeProof.LocalWireTransfer
