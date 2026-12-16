import TableABI

/-!
Interpret the two payload destructors on decoded vector descriptors.
The C helper ignores the request size. We retain it to check the ABI.
The model faults on malformed descriptors and invalid releases. The
C program itself does not check these preconditions.
-/
namespace NativeProof.PayloadC
open GrowHeap (Heap put)
open GetAllocation (Bytes)
open TableABI (Stored pack little word)

abbrev Raw := List UInt8

inductive Guard where
  | capacity | length | always

structure Program where
  forwards : Nat
  guard : Guard
  useCapacity : Bool
  release : Bool

def program : Program := @program@

def owner (d : Raw) : Option Nat :=
  if little (d.drop 16) = 0 then none else some (little (d.take 8))

def request (code : Program) (d : Raw) : Option (Nat × Nat) :=
  let n := little ((d.drop 8).take 8)
  let cap := little (d.drop 16)
  let test := match code.guard with
    | .capacity => cap
    | .length => n
    | .always => 1
  if test = 0 then none else some (little (d.take 8), if code.useCapacity then cap else n)

def execute (code : Program) (pool : Heap) (d : Raw) : Option Heap := do
  let _ ← TableABI.read pool d
  match request code d with
  | none => return pool
  | some (p, _) =>
    if code.release then
      if (pool p).isSome then return put pool p none else failure
    else return pool

def forward (code : Program) (d : Raw) (pool : Heap) : Nat → Option Heap
  | 0 => some pool
  | n+1 => (execute code pool d).bind fun next => forward code d next n

def drop (pool : Heap) (d : Raw) := execute program pool d

def drop_key (pool : Heap) (d : Raw) := forward program d pool program.forwards

theorem key (pool : Heap) (d : Raw) : drop_key pool d = drop pool d := by
  change (execute program pool d).bind some = execute program pool d
  simp

variable {pool after : Heap} {d : Raw} {v : Bytes} {p : Nat}

private theorem size (n x : Nat) : (word n x).length = n := by
  induction n generalizing x <;> simp [word, *]

theorem requested {n cap : Nat} (fit : p < 2^64) (limit : cap ≤ ByteReserve.limit) :
    request program (pack p n cap) = if cap = 0 then none else some (p, cap) := by
  have small : cap < 256^8 := Nat.lt_of_le_of_lt limit (by decide)
  have skip : (pack p n cap).drop 16 = word 8 cap := by
    rw [pack, ← List.append_assoc, List.drop_left' (by simp [size])]
  change (if little ((pack p n cap).drop 16) = 0 then none else
    some (little ((pack p n cap).take 8), little ((pack p n cap).drop 16))) = _
  rw [skip, TableABI.roundtrip _ _ small, pack, List.take_left' (size 8 p), TableABI.roundtrip _ _ fit]

theorem name {n cap : Nat} (fit : p < 2^64) (limit : cap ≤ ByteReserve.limit) :
    owner (pack p n cap) = if cap = 0 then none else some p := by
  have small : cap < 256^8 := Nat.lt_of_le_of_lt limit (by decide)
  have skip : (pack p n cap).drop 16 = word 8 cap := by
    rw [pack, ← List.append_assoc, List.drop_left' (by simp [size])]
  rw [owner, skip, TableABI.roundtrip _ _ small, pack, List.take_left' (size 8 p), TableABI.roundtrip _ _ fit]

theorem live (ok : Stored pool v d) (hit : owner d = some p) : pool p ≠ none := by
  obtain ⟨q, n, cap, rfl, fit, _, limit, state⟩ := ok
  rw [name fit limit] at hit
  rcases state with ⟨eq, _⟩ | ⟨ne, _, raw, addr, _, _⟩
  · simp [eq] at hit
  · rw [if_neg ne, Option.some.injEq] at hit
    subst p
    simp [addr]

theorem frame (ok : Stored pool v d) (same : ∀ p, owner d = some p → after p = pool p) :
    Stored after v d := by
  obtain ⟨q, n, cap, rfl, fit, room, limit, state⟩ := ok
  refine ⟨q, n, cap, rfl, fit, room, limit, ?_⟩
  rcases state with empty | ⟨used, ne, raw, addr, size, eq⟩
  · exact .inl empty
  · exact .inr ⟨used, ne, raw, (same q (by rw [name fit limit, if_neg used])).trans addr, size, eq⟩

theorem dropped (ok : Stored pool v d) :
    drop pool d = some (match owner d with | none => pool | some q => put pool q none) := by
  have valid := (TableABI.decodes ok).1
  obtain ⟨q, n, cap, rfl, fit, _, limit, state⟩ := ok
  rw [drop, execute, valid, Option.bind_eq_bind, Option.bind_some, requested fit limit, name fit limit]
  rcases state with ⟨empty, _⟩ | ⟨used, _, raw, addr, _, _⟩
  · rw [if_pos empty, if_pos empty]
    rfl
  · simp [used, addr, program]

theorem zero (pool : Heap) (p : Nat) (fit : p < 2^64) :
    drop pool (pack p 0 0) = some pool := by
  have ok : Stored pool [] (pack p 0 0) :=
    ⟨p, 0, 0, rfl, fit, Nat.le_refl _, Nat.zero_le _, .inl ⟨rfl, rfl⟩⟩
  rw [dropped ok, name fit (Nat.zero_le _)]
  rfl

theorem absent (hit : owner d = some p) (gone : pool p = none) : drop pool d = none := by
  unfold owner at hit
  split at hit
  · contradiction
  · rename_i nonzero
    rw [Option.some.injEq] at hit
    rw [drop, execute]
    cases TableABI.read pool d with
    | none => rfl
    | some _ =>
      simp [request, program, nonzero, hit, gone]
      rfl

theorem repeated (ok : Stored pool v d) (hit : owner d = some p) :
    (drop pool d).bind (fun next => drop next d) = none := by
  rw [dropped ok, hit, Option.bind_some]
  exact absent hit (by simp [put])

@edits@

-- The spare buffer has zero visible bytes and still owns allocation 9.
-- The sentinel has identical pointer and length words but no ownership.
private def test : Heap := fun q => if q = 9 then some [7, 8, 9] else none
private def spare := pack 9 0 3
private def borrowed := pack 9 0 0

private def observe (code : Program) (d : Raw) :=
  (forward code d test code.forwards).map (fun h => h 9)

theorem changed :
    observe program spare = some none ∧
    observe skipKey spare = some (some [7, 8, 9]) ∧
    observe twiceKey spare = none ∧
    observe skipEmpty spare = some (some [7, 8, 9]) ∧
    observe leak spare = some (some [7, 8, 9]) ∧
    observe program borrowed = some (some [7, 8, 9]) ∧
    observe sentinel borrowed = some none ∧
    request program spare = some (9, 3) ∧ request wrongSize spare = some (9, 0) := by
  decide +kernel

theorem faults :
    observe program (spare.take 23) = none ∧
    observe program (spare ++ [0]) = none ∧
    observe program (pack 9 4 3) = none ∧
    observe program (pack 9 2 2) = none ∧
    observe program (pack 10 0 3) = none ∧
    observe program (pack 0 0 3) = none ∧
    observe program (pack 9 1 0) = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``key
  checkNativeProofAxioms ``requested
  checkNativeProofAxioms ``name
  checkNativeProofAxioms ``live
  checkNativeProofAxioms ``frame
  checkNativeProofAxioms ``dropped
  checkNativeProofAxioms ``zero
  checkNativeProofAxioms ``absent
  checkNativeProofAxioms ``repeated
  checkNativeProofAxioms ``changed
  checkNativeProofAxioms ``faults

end NativeProof.PayloadC
