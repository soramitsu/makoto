import LocalStdioEffects

/-!
Forwarding at the successful library boundary. Caller operands are
already evaluated, correctly typed and stable. Text denotes bytes before
a terminating NUL. Decimal numbers use the fixed C locale. Unsupported
conversions, including %n, are outside this model. The receipt compares
the copy with the positional read, even if the wrapper's length test
alone would miss a difference.

The caller can inspect the successful result class and logical bytes.
The harness uses only the sign of fputs. It does not consume errno,
private journal/storage, descriptor numbers, physical offsets or timing.
Failed library calls may have written bytes. No result is inferred for
them. A failed check after a successful write retains that write.
-/
namespace NativeProof.LocalStdioForward
open LocalStdioEffects (Stream logical flush write pread)

inductive Piece where
  | text (bytes : List Nat)
  | decimal (n : Int)
  | char (c : Int)
  | unsupported

private def textBytes (xs : List Nat) : Option (List Nat) :=
  if xs.all (fun b => 0 < b && b < 256) then some xs else none

def render : List Piece → Option (List Nat)
  | [] => some []
  | p :: ps => do
    let bs ← match p with
      | .text xs => textBytes xs
      | .decimal n => some ((toString n).toList.map Char.toNat)
      | .char c => some [(c % 256).toNat]
      | .unsupported => none
    return bs ++ (← render ps)

inductive Call where
  | formatted (parts : List Piece)
  | puts (text : List Nat)
  | putc (c : Int)
  | block (width count : Nat) (data : List Nat)

def payload : Call → Option (List Nat)
  | .formatted ps => render ps
  | .puts xs => textBytes xs
  | .putc c => some [(c % 256).toNat]
  | .block w n xs =>
    if xs.length = w*n ∧ xs.all (· < 256) then some xs else none

-- A zero-extent fwrite forwards once, without an output_record or pread.
def bypass : Call → Bool
  | .block w n _ => w == 0 || n == 0
  | _ => false

inductive Answer where
  | success
  | value (n : Nat)
deriving DecidableEq

-- A negative stdio return is represented by none.
def library (c : Call) (rc : Option Nat) : Option (List Nat × Answer) := do
  let bs ← payload c
  let ret ← rc
  let answer ← match c with
    | .formatted _ => if ret = bs.length then some (.value ret) else none
    | .puts _ => some .success
    | .putc x => if ret = (x % 256).toNat then some (.value ret) else none
    | .block _ n _ => if ret = (if bypass c then 0 else n) then some (.value ret) else none
  return (bs, answer)

def plain (policy : Nat → Nat) (s : Stream) (c : Call) (rc : Option Nat) :=
  (library c rc).map fun (bs, a) =>
    (if bypass c then s else write false policy s bs, a)

-- The copy is an independent vsnprintf outcome. A missing copy or a
-- reported length that leaves no room for the terminator stops before
-- vfprintf. Other primitives do not depend on the copy.
def prepare (c : Call) (copy : Option (List Nat)) : Option (List Nat) :=
  match c with
  | .formatted _ => copy.bind fun bs => if bs.length < 4096 then some bs else none
  | .block w n _ => if w*n ≤ 256*1024 then payload c else none
  | _ => payload c

inductive Outcome where
  | blocked
  | failed
  | stopped (after : Stream)
  | done (after : Stream) (answer : Answer) (hook : Option (List Nat))
deriving DecidableEq

-- late covers successful additional file/identity, space and I/O checks.
def checked (policy : Nat → Nat) (s : Stream) (c : Call) (rc : Option Nat)
    (copy : Option (List Nat)) (late : Bool) : Outcome :=
  match prepare c copy with
  | none => .blocked
  | some saved =>
    match library c rc with
    | none => .failed
    | some (bs, a) =>
      if bypass c then .done s a none
      else
        let after := write true policy s bs
        let read := pread after (logical s).length bs.length
        if late ∧ bs.length ≤ 4096 ∧ bs.length = saved.length ∧ read.1 = saved then
          .done read.2 a (some saved)
        else .stopped after

theorem forwarded {policy : Nat → Nat} {s after : Stream} {c : Call}
    {rc : Option Nat} {copy hook : Option (List Nat)} {late : Bool} {answer : Answer}
    (ok : checked policy (flush s) c rc copy late = .done after answer hook) :
    ∃ t bs, library c rc = some (bs, answer) ∧ plain policy s c rc = some (t, answer) ∧
      flush t = after ∧ hook = (if bypass c then none else some bs) := by
  unfold checked at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · rename_i bs a success
      split at ok
      · rename_i skip
        cases ok
        exact ⟨s, bs, success, by simp [plain, success, skip], rfl, by simp [skip]⟩
      · rename_i active
        have read := (LocalStdioEffects.position policy (flush s) bs).2.2
        simp only [read] at ok
        split at ok
        · rename_i accepted
          cases ok
          refine ⟨write false policy s bs, bs, success, by simp [plain, success, active],
            LocalStdioEffects.forwarded _ _ _, ?_⟩
          rw [if_neg active, accepted.2.2.2]
        · contradiction

-- Contexts may use all logical bytes and successful return values,
-- including the count for formatted and block output.
theorem context {α : Type} (use : List Nat → Bool → Answer → α)
    {policy : Nat → Nat} {s after : Stream} {c : Call}
    {rc : Option Nat} {copy hook : Option (List Nat)} {late : Bool} {answer : Answer}
    (ok : checked policy (flush s) c rc copy late = .done after answer hook) :
    (plain policy s c rc).map (fun (t, a) => use (logical t) t.live a) =
      some (use (logical after) after.live answer) := by
  obtain ⟨t, _, _, effect, rfl, _⟩ := forwarded ok
  simp [effect, logical, flush]

theorem controls :
    let p := fun _ : Nat => 0
    let s := LocalStdioEffects.initial 65
    let fmt := Call.formatted [.text [97], .char 10]
    let bs := [97,10]
    let after := write true p s bs
    checked p s fmt (some 2) (some bs) true = .done after (.value 2) (some bs) ∧
    checked p s fmt (some 2) none true = .blocked ∧
    checked p s fmt (some 2) (some [98,10]) true = .stopped after ∧
    checked p s fmt (some 2) (some bs) false = .stopped after ∧
    checked p s fmt none (some bs) true = .failed ∧
    library (.formatted [.unsupported]) (some 0) = none ∧
    library (.puts [97,0,98]) (some 1) = none ∧
    library (.puts [97]) (some 3) = library (.puts [97]) (some 1) ∧
    library (.putc (-1)) (some 255) = some ([255], .value 255) ∧
    library (.putc 0) (some 1) = none ∧
    library (.block 1 2 [10,0]) (some 1) = none ∧
    library (.block 2 1 [10,0]) (some 1) = some ([10,0], .value 1) ∧
    checked p s (.block 0 4 []) (some 0) none false = .done s (.value 0) none := by
  decide +kernel

theorem truncated (ps : List Piece) (bs : List Nat) (large : 4096 ≤ bs.length)
    (policy : Nat → Nat) (s : Stream) (rc : Option Nat) (late : Bool) :
    checked policy s (.formatted ps) rc (some bs) late = .blocked := by
  simp [checked, prepare, Nat.not_lt.mpr large]

run_cmd do
  checkNativeProofAxioms ``forwarded
  checkNativeProofAxioms ``context
  checkNativeProofAxioms ``controls
  checkNativeProofAxioms ``truncated

end NativeProof.LocalStdioForward
