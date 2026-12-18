import TransferBytesLayout

/-!
An inline table occupies four 24-byte headers. Each write names an
absolute address and one word. Replay validates the exact field even
if the old and new words are equal. During a grow, capacity may already
have changed while the pointer field has yet to be installed.
-/
namespace NativeProof.HeaderWords
open TableABI (Raw word little pack)
open TransferBytes (Memory Known Outside place)
open TransferBytesLayout (keep)

structure Value where
  ptr : Nat
  len : Nat
  cap : Nat
  deriving Repr, DecidableEq

def Fits (v : Value) := v.ptr < 2^64 ∧ v.len < 2^64 ∧ v.cap < 2^64

def Represents (m : Memory) (table : Nat) (xs : List Value) : Prop :=
  xs.length = 4 ∧ ∀ (i : Nat) (v : Value), xs[i]? = some v →
    Fits v ∧ Known m (table + i*24) (pack v.ptr v.len v.cap)

def zero : List Value := List.replicate 4 ⟨0,0,0⟩

def «initialize» (m : Memory) (table : Nat) : Memory := place m table (List.replicate 96 0)

def store (m : Memory) (p x : Nat) : Memory := place m p (word 8 x)

def update (v : Value) (p q x : Nat) : Option Value :=
  if q = p then some {v with ptr := x}
  else if q = p+8 then some {v with len := x}
  else if q = p+16 then some {v with cap := x}
  else none

def step (table : Nat) (xs : List Value) (w : Nat × Nat) : Option (List Value) :=
  let i := (w.1 - table) / 24
  if xs.length = 4 ∧ 0 < table ∧ table % 8 = 0 ∧ table + 96 ≤ 2^64 ∧ w.2 < 2^64 then do
    let v ← xs[i]?
    let changed ← update v (table+i*24) w.1 w.2
    return xs.set i changed
  else none

def replay (table : Nat) (xs : List Value) (ws : List (Nat × Nat)) :=
  ws.foldlM (step table) xs

def run (m : Memory) (ws : List (Nat × Nat)) :=
  ws.foldl (fun h w => store h w.1 w.2) m

variable {m : Memory} {table p q x : Nat} {v changed : Value}
  {xs ys : List Value} {w : Nat × Nat} {ws : List (Nat × Nat)}

private theorem width (n x : Nat) : (word n x).length = n := by
  induction n generalizing x <;> simp [word, *]

private theorem fields :
    Known m p (pack v.ptr v.len v.cap) ↔
      Known m p (word 8 v.ptr) ∧ Known m (p+8) (word 8 v.len) ∧
        Known m (p+16) (word 8 v.cap) := by
  rw [pack, TransferBytesLayout.split, TransferBytesLayout.split, width, width, Nat.add_assoc]

theorem initialized (m : Memory) (table : Nat) :
    Represents («initialize» m table) table zero ∧ Outside m («initialize» m table) table 96 := by
  unfold «initialize»
  obtain ⟨all, outside⟩ := TransferBytes.installed m table (List.replicate 96 0)
  rw [List.length_replicate] at outside
  refine ⟨⟨rfl, ?_⟩, outside⟩
  intro i v pos
  have lt : i < 4 := (List.getElem?_eq_some_iff.mp pos).choose
  rw [zero, List.getElem?_replicate_of_lt lt, Option.some.injEq] at pos
  subst v
  refine ⟨by unfold Fits; decide, ?_⟩
  change Known _ _ (pack 0 0 0)
  rw [show pack 0 0 0 = List.replicate 24 0 by decide]
  intro j hj
  rw [List.length_replicate] at hj
  have inside : i*24 + j < 96 := by omega
  rw [Nat.add_assoc, all (i*24+j) (by simpa using inside),
    List.getElem?_replicate_of_lt inside, List.getElem?_replicate_of_lt hj]

theorem written (m : Memory) (q x : Nat) :
    Known (store m q x) q (word 8 x) ∧ Outside m (store m q x) q 8 := by
  have result := TransferBytes.installed m q (word 8 x)
  rw [width] at result
  exact result

theorem edited (fit : Fits v) (cell : Known m p (pack v.ptr v.len v.cap))
    (size : x < 2^64) (selected : update v p q x = some changed) :
    p ≤ q ∧ q+8 ≤ p+24 ∧ Fits changed ∧
      Known (store m q x) p (pack changed.ptr changed.len changed.cap) := by
  obtain ⟨ptr, len, cap⟩ := fields.mp cell
  obtain ⟨a, b, c⟩ := fit
  obtain ⟨installed, outside⟩ := written m q x
  unfold update at selected
  split at selected
  · rename_i hit
    subst q
    cases Option.some.inj selected
    refine ⟨by omega, by omega, ⟨size,b,c⟩, fields.mpr ⟨installed, ?_, ?_⟩⟩
    · exact keep len outside (by rw [width]; omega)
    · exact keep cap outside (by rw [width]; omega)
  split at selected
  · rename_i hit
    subst q
    cases Option.some.inj selected
    refine ⟨by omega, by omega, ⟨a,size,c⟩, fields.mpr ⟨?_, installed, ?_⟩⟩
    · exact keep ptr outside (by rw [width]; omega)
    · exact keep cap outside (by rw [width]; omega)
  split at selected
  · rename_i hit
    subst q
    cases Option.some.inj selected
    refine ⟨by omega, by omega, ⟨a,b,size⟩, fields.mpr ⟨?_, ?_, installed⟩⟩
    · exact keep ptr outside (by rw [width]; omega)
    · exact keep len outside (by rw [width]; omega)
  · contradiction

theorem single (before : Represents m table xs) (accepted : step table xs w = some ys) :
    Represents (store m w.1 w.2) table ys ∧ Outside m (store m w.1 w.2) table 96 := by
  obtain ⟨n, cells⟩ := before
  simp only [step] at accepted
  split at accepted
  · rename_i valid
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
    obtain ⟨v, got, changed, selected, rfl⟩ := accepted
    let i := (w.1-table)/24
    have lt : i < xs.length := (List.getElem?_eq_some_iff.mp got).choose
    obtain ⟨fit, cell⟩ := cells i v got
    obtain ⟨start, stop, bounded, known⟩ := edited fit cell valid.2.2.2.2 selected
    have frame := (written m w.1 w.2).2
    refine ⟨⟨by simpa only [List.length_set] using n, ?_⟩, ?_⟩
    · intro j d hit
      by_cases same : i = j
      · subst j
        rw [List.getElem?_set_self lt, Option.some.injEq] at hit
        subst d
        exact ⟨bounded, known⟩
      rw [List.getElem?_set_ne same] at hit
      obtain ⟨small, previous⟩ := cells j d hit
      refine ⟨small, keep previous frame ?_⟩
      simp only [pack, List.length_append, width]
      omega
    · intro z apart
      exact frame z (by omega)
  · contradiction

theorem simulate (before : Represents m table xs) (accepted : replay table xs ws = some ys) :
    Represents (run m ws) table ys ∧ Outside m (run m ws) table 96 := by
  unfold replay at accepted
  induction ws generalizing m xs with
  | nil =>
    cases Option.some.inj accepted
    exact ⟨before, fun _ _ => rfl⟩
  | cons w ws ih =>
    rw [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨next, applied, rest⟩ := accepted
    obtain ⟨after, first⟩ := single before applied
    obtain ⟨done, tail⟩ := ih after rest
    exact ⟨done, fun z ext => (tail z ext).trans (first z ext)⟩

-- Every prefix has its own four headers, including the instant
-- between the capacity write in mk_vec_grow and the pointer write.
theorem prefixReplay {pre post : List (Nat × Nat)} (before : Represents m table xs)
    (accepted : replay table xs (pre ++ post) = some ys) :
    ∃ mid, replay table xs pre = some mid ∧ replay table mid post = some ys ∧
      Represents (run m pre) table mid ∧ Outside m (run m pre) table 96 := by
  unfold replay at accepted
  rw [List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨mid, first, rest⟩ := accepted
  exact ⟨mid, first, rest, simulate (ws := pre) before first⟩

theorem untouched (apart : ∀ w ∈ ws, p < w.1 ∨ w.1+8 ≤ p) :
    run m ws p = m p := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    have next := ih (m := store m w.1 w.2) (fun _ h => apart _ (List.mem_cons_of_mem _ h))
    exact next.trans ((written m w.1 w.2).2 p (apart _ (List.mem_cons_self ..)))

-- Readback fails on missing bytes. In particular it does not invent
-- zero words for a header that has never been initialized.
private def fetch (m : Memory) : Nat → Nat → Option Raw
  | _, 0 => some []
  | p, n+1 => do
    let b ← m p
    let tail ← fetch m (p+1) n
    return b :: tail

private theorem fetched {raw : Raw} (held : Known m p raw) :
    fetch m p raw.length = some raw := by
  induction raw generalizing p with
  | nil => rfl
  | cons b raw ih =>
    have first : m p = some b := by simpa using held 0 (by simp)
    have tail : Known m (p+1) raw := by
      intro i hi
      rw [show p+1+i = p+(i+1) by omega, held _ (by simp [hi]), List.getElem?_cons_succ]
    simp [fetch, first, ih tail]

def load (m : Memory) (p : Nat) : Option Nat := (fetch m p 8).map little

private theorem loaded (small : x < 2^64) (held : Known m p (word 8 x)) :
    load m p = some x := by
  have got := fetched held
  rw [width] at got
  rw [load, got, Option.map_some, TableABI.roundtrip 8 x small]

def read (m : Memory) (p : Nat) : Option Value := do
  let ptr ← load m p
  let len ← load m (p+8)
  let cap ← load m (p+16)
  return ⟨ptr,len,cap⟩

theorem readback {i : Nat} (state : Represents m table xs) (hit : xs[i]? = some v) :
    read m (table+i*24) = some v := by
  obtain ⟨⟨a,b,c⟩, cell⟩ := state.2 i v hit
  obtain ⟨ptr,len,cap⟩ := fields.mp cell
  simp [read, loaded a ptr, loaded b len, loaded c cap]

theorem unique (left : Represents m table xs) (right : Represents m table ys) : xs = ys := by
  apply List.ext_getElem (left.1.trans right.1.symm)
  intro i l r
  exact Option.some.inj ((readback left (List.getElem?_eq_getElem l)).symm.trans
    (readback right (List.getElem?_eq_getElem r)))

private def trial := [(1040, 2), (1024, 4096), (1032, 1), (1112, 8)]
private def fixture : Memory := fun _ => none

theorem controls :
    replay 1024 zero trial = some [⟨4096,1,2⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,8⟩] ∧
    read (run («initialize» fixture 1024) trial) 1024 = some ⟨4096,1,2⟩ ∧
    read (run fixture trial) 1096 = none ∧
    replay 1024 zero [(1023,0)] = none ∧ replay 1024 zero [(1031,0)] = none ∧
    replay 1024 zero [(1120,0)] = none ∧ replay 1025 zero [(1025,0)] = none ∧
    replay 1024 zero [(1040,2^64)] = none ∧
    replay (2^64-88) zero [(2^64-88,0)] = none ∧
    replay (2^64-96) zero [(2^64-8,2^64-1)] =
      some [⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,2^64-1⟩] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``initialized
  checkNativeProofAxioms ``written
  checkNativeProofAxioms ``edited
  checkNativeProofAxioms ``single
  checkNativeProofAxioms ``simulate
  checkNativeProofAxioms ``prefixReplay
  checkNativeProofAxioms ``untouched
  checkNativeProofAxioms ``readback
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``controls

end NativeProof.HeaderWords
