import LocalCEntryAppend
import LocalCPrepareInitial

/-!
The empty vector arm of mk_fn28 and mk_vec_grow. Read the two
caller operands, the capacity in the fast path, the two capacity
operands of the conditional, then both old allocation arguments.
An unsupported arm stops. The nonescaping ok byte and scalar
temporaries are projected to values. The allocator continuation is
reached only for a null old pointer, zero old extent and 48 bytes.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Run Static zeroWord assign assignInserts)
open LocalCEntry (append entryInserts zeroPart)
open LocalCHash (load loadInserts joinInserts)
open LocalCTableInit (Zero)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCLookupIO (seq)

def limit := 4611686018427387904 / (48 : Nat)

def request (src bytes next : Nat) (k : Code) : Code :=
  if src = 0 ∧ bytes * 48 = 0 ∧ next * 48 = 48 then k else .stop

def realloc (ptr want test doubled old bytes : Nat) (k : Code) : Code :=
  let next := if test ≤ limit / 2 ∧ doubled * 2 > want then doubled * 2 else want
  request (if old = 0 then 0 else ptr) bytes next k

def choose (v : Visible) (a ptr want : Nat) (k : Code) : Code :=
  load v (a+16) 8 fun test =>
    if test ≤ limit / 2 then
      load v (a+16) 8 fun doubled =>
        if doubled * 2 > want then .stop else
          load v (a+16) 8 fun old =>
          load v (a+16) 8 fun bytes => realloc ptr want test doubled old bytes k
    else .stop

def grow (v : Visible) (a : Nat) (k : Code) :=
  load v a 8 fun ptr =>
  load v (a+8) 8 fun len =>
  load v (a+16) 8 fun cap =>
    if 1 ≤ (cap + 2^64 - len) % 2^64 then .stop else
    if len > limit ∨ 1 > limit - len then .stop else choose v a ptr (len+1) k

variable {m u : Memory} {v : Visible} {a : Nat} {p : Policy} {k : Code}

theorem requestInserts (src bytes next : Nat) (keep : Inserts v k k) :
    Inserts v (request src bytes next k) (request src bytes next k) := by
  unfold request
  split
  · exact keep
  · exact .stop

theorem chooseInserts (ptr want : Nat) (keep : Inserts v k k) :
    Inserts v (choose v a ptr want k) (choose v a ptr want k) := by
  apply loadInserts
  intro test
  split
  · apply loadInserts
    intro doubled
    split
    · exact .stop
    · apply loadInserts
      intro old
      apply loadInserts
      intro bytes
      exact requestInserts _ _ _ keep
  · exact .stop

theorem growInserts (keep : Inserts v k k) : Inserts v (grow v a k) (grow v a k) := by
  apply loadInserts
  intro ptr
  apply loadInserts
  intro len
  apply loadInserts
  intro cap
  split
  · exact .stop
  split
  · exact .stop
  exact chooseInserts _ _ keep

theorem choice (s : Static v m) (bound : a+24 ≤ 8192) (empty : Zero m a 24)
    (next : Run v p k m u) : Run v p (choose v a 0 1 k) m u := by
  have cap := zeroWord (v := v) (a := a+16) (n := 8) (s.pub (by omega))
    (zeroPart empty (by omega) (by omega))
  apply Run.read cap
  · intro test
    split
    · apply loadInserts
      intro doubled
      split
      · exact .stop
      apply loadInserts
      intro old
      apply loadInserts
      intro bytes
      exact requestInserts _ _ _ next.added
    · exact .stop
  rw [if_pos (Nat.zero_le _)]
  apply Run.read cap
  · intro doubled
    split
    · exact .stop
    apply loadInserts
    intro old
    apply loadInserts
    intro bytes
    exact requestInserts _ _ _ next.added
  rw [if_neg (by decide : ¬ 0 * 2 > 1)]
  apply Run.read cap
  · intro old
    apply loadInserts
    intro bytes
    exact requestInserts _ _ _ next.added
  apply Run.read cap
  · intro bytes
    exact requestInserts _ _ _ next.added
  exact next

theorem requested (s : Static v m) (bound : a+24 ≤ 8192) (empty : Zero m a 24)
    (next : Run v p k m u) : Run v p (grow v a k) m u := by
  have get {b : Nat} (lo : a ≤ b) (hi : b+8 ≤ a+24) :=
    zeroWord (v := v) (n := 8) (s.pub (a := b) (by omega)) (zeroPart empty lo hi)
  have branch (ptr len cap : Nat) :
      let code : Code := if 1 ≤ (cap + 2^64 - len) % 2^64 then .stop else
        if len > limit ∨ 1 > limit - len then .stop else choose v a ptr (len+1) k
      Inserts v code code := by
    dsimp only
    split
    · exact .stop
    split
    · exact .stop
    exact chooseInserts _ _ next.added
  apply Run.read (get (Nat.le_refl a) (by omega)) (fun ptr =>
    loadInserts (fun len => loadInserts (branch ptr len)))
  apply Run.read (get (b := a+8) (by omega) (by omega)) (fun len => loadInserts (branch 0 len))
  apply Run.read (get (b := a+16) (by omega) (by omega)) (branch 0 0)
  exact choice s bound empty next

theorem appendInserts (v : Visible) (a d : Nat) (bs : List Byte) :
    Inserts v (append v a d bs) (append v a d bs) := by
  apply joinInserts (joinInserts (assignInserts v (a+16) 1) (assignInserts v a d))
  apply loadInserts
  intro len
  apply loadInserts
  intro cap
  split
  · exact .stop
  · exact entryInserts ..

run_cmd do
  checkNativeProofAxioms ``requestInserts
  checkNativeProofAxioms ``chooseInserts
  checkNativeProofAxioms ``growInserts
  checkNativeProofAxioms ``choice
  checkNativeProofAxioms ``requested
  checkNativeProofAxioms ``appendInserts

end NativeProof.LocalCAppend
