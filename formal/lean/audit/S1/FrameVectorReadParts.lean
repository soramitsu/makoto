import FrameVectorOriginGuard

/-! A successful prefix read returns its untouched suffix. Counted
    lists therefore delimit one another even when several cursor or
    writeback lists have equal lengths. -/

namespace NativeProof.Frames.Vector.Readback
open RuntimeFrame RuntimeEntry RuntimeTrace TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Reader (α : Type) := List Nat → Option (α × List Nat)

def many {α : Type} (item : Reader α) : Nat → Reader (List α)
  | 0,raw => some ([],raw)
  | n+1,raw => do
    let (x,rest) ← item raw
    let (xs,left) ← many item n rest
    return (x::xs,left)

theorem sequence {α β : Type} {item : Reader β} {write : α → List Nat} {observe : α → β}
    (xs : List α) (tail : List Nat)
    (ok : ∀ x ∈ xs, ∀ rest, item (write x ++ rest) = some (observe x,rest)) :
    many item xs.length (xs.flatMap write ++ tail) = some (xs.map observe,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have each := ih (fun y mem => ok y (List.mem_cons_of_mem _ mem))
    simp [many,ok x List.mem_cons_self,each]

def readPair : Reader (Nat × Nat)
  | k::d::tail => some ((k,d),tail)
  | _ => none

def readLink : Reader Cursor.Link
  | size::0::tail => some (⟨size,none⟩,tail)
  | size::1::dst::count::raw => do
    let (roots,tail) ← many readPair count raw
    return (⟨size,some ⟨dst,roots⟩⟩,tail)
  | _ => none

theorem link (l : Cursor.Link) (tail : List Nat) :
    readLink (Trace.link l ++ tail) = some (l,tail) := by
  rcases l with ⟨size,_|⟨dst,writes⟩⟩
  · rfl
  have ok := sequence (item := readPair) (write := fun x : Nat × Nat => [x.1,x.2])
    (observe := id) writes tail (fun _ _ _ => rfl)
  simp [Trace.link,readLink,ok]

inductive Position where
  | block (size pc : Nat)
  | loop (phase : Cursor.Phase)

def position : Cursor.Cursor → Position
  | .block stmts pc => .block stmts.length pc
  | .loop _ _ _ phase => .loop phase

def readCursor : Reader Position
  | 0::size::pc::tail => some (.block size pc,tail)
  | 1::tail => some (.loop .top,tail)
  | 2::tail => some (.loop .head,tail)
  | 3::tail => some (.loop .body,tail)
  | _ => none

theorem cursor (c : Cursor.Cursor) (tail : List Nat) :
    readCursor (Trace.cursor c ++ tail) = some (position c,tail) := by
  cases c with
  | block => rfl
  | loop _ _ _ phase => cases phase <;> rfl

def readValue : Reader Value
  | 0::0::tail => some (.flag false,tail)
  | 0::1::tail => some (.flag true,tail)
  | 1::n::tail => some (.number .word n,tail)
  | 2::n::tail => some (.number .size n,tail)
  | 3::n::tail => some (.number .shift n,tail)
  | 4::n::raw => do
    guard (n ≤ raw.length)
    return (.words (raw.take n),raw.drop n)
  | _ => none

theorem array (xs tail : List Nat) :
    readValue (Trace.value (.words xs) ++ tail) = some (.words xs,tail) := by
  simp [Trace.value,readValue,guard]

theorem value {v : Value} {t : Ty} (ok : Fits v t) (tail : List Nat) :
    readValue (Trace.value v ++ tail) = some (v,tail) := by
  cases v with
  | flag b => cases b <;> rfl
  | words xs => exact array xs tail
  | number tag n =>
    cases tag <;> first | rfl | simp only [Fits] at ok
    all_goals obtain ⟨rfl,h⟩ := ok; simp [wordType] at h

run_cmd do
  checkNativeProofAxioms ``sequence
  checkNativeProofAxioms ``link
  checkNativeProofAxioms ``cursor
  checkNativeProofAxioms ``value

end NativeProof.Frames.Vector.Readback
