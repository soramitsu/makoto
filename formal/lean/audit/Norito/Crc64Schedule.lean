import Makoto.Crc64Fold

/-! Compose the stride and merge contracts for a variable-length machine run.
The first lane already contains the seeded pre; every word in the remaining
stream contributes its CRC from a zero register. -/
namespace Norito.Crc64Schedule
open Makoto.Crc64 Makoto.Crc64Fold

abbrev Byte := BitVec 8

/-- Each transition describes the ordered residues in the live lanes followed
by the remaining input words. A join can pair live lanes with one another or
with a newly loaded equal-size group. -/
inductive Run : List Word → List Word → Prop
  | stop (xs) : Run xs xs
  | join {a b tail final : List Word} {n : Nat} (ha : a.length = n) (hb : b.length = n)
      (rest : Run (joinLanes n a b ++ tail) final) : Run ((a ++ b) ++ tail) final

theorem run_correct {before after : List Word} (run : Run before after) :
    ordered 0 after = ordered 0 before := by
  induction run with
  | stop => rfl
  | join ha hb _ ih =>
    rw [ih]
    simp only [ordered, List.foldl_append]
    apply congrArg (fun s => List.foldl (fun acc x => blocks 1 acc ^^^ x) s _)
    simpa only [ordered, List.foldl_append] using joinLanes_correct _ _ _ ha hb

/-- A normal exit with the one remaining lane represents the initial pre
and every subsequently absorbed original wire block in order. -/
theorem final_correct (before : List Word) (last : Word) (run : Run before [last]) :
    last = ordered 0 before := by
  have h := run_correct run
  change advance 128 (0 : Word) ^^^ last = ordered 0 before at h
  have zero : advance 128 (0 : Word) = 0 := by decide +kernel
  rw [zero] at h
  have left (x : Word) : (0 : Word) ^^^ x = x := by simp [Word]
  simpa only [left] using h

private theorem chain {a b c : List Word} (left : Run a b) (right : Run b c) : Run a c := by
  induction left with
  | stop => exact right
  | join ha hb _ ih => exact .join ha hb (ih right)

private def joinNext (n : Nat) (xs : List Word) :=
  joinLanes n (xs.take n) ((xs.drop n).take n) ++ xs.drop (n+n)

private theorem joinNext_len (n : Nat) (xs : List Word) (h : n+n ≤ xs.length) :
    (joinNext n xs).length = xs.length - n := by
  simp only [joinNext, joinLanes, List.length_append, List.length_zipWith, List.length_take, List.length_drop]
  omega

private theorem joinNext_run (n : Nat) (xs : List Word) (h : n+n ≤ xs.length) :
    Run xs (joinNext n xs) := by
  let a := xs.take n
  let b := (xs.drop n).take n
  let tail := xs.drop (n+n)
  have ha : a.length = n := by simp [a]; omega
  have hb : b.length = n := by simp [b]; omega
  have split : (a ++ b) ++ tail = xs := by
    dsimp [a,b,tail]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have step := Run.join (n := n) (a := a) (b := b) (tail := tail) ha hb (Run.stop _)
  rwa [split] at step

/-- While two groups are available, fold the first into the second and move
the read and optional write pointers over the newly absorbed group. -/
def sweep (n : Nat) (xs : List Word) : List Word :=
  if _h : 0 < n ∧ n+n ≤ xs.length then sweep n (joinNext n xs) else xs
termination_by xs.length
decreasing_by rw [joinNext_len _ _ (by omega)]; omega

theorem sweep_correct (n : Nat) (xs : List Word) (hn : 0 < n) (hx : 0 < xs.length) :
    Run xs (sweep n xs) ∧ 0 < (sweep n xs).length ∧ (sweep n xs).length < n+n := by
  rw [sweep]
  split
  next h =>
    have len := joinNext_len n xs h.2
    obtain ⟨nextRun,lo,hi⟩ := sweep_correct n (joinNext n xs) hn (by omega)
    exact ⟨chain (joinNext_run n xs h.2) nextRun,lo,hi⟩
  next h => exact ⟨.stop _,hx,by omega⟩
termination_by xs.length
decreasing_by rw [joinNext_len _ _ (by omega)]; omega

/-- The machine starts the one-lane loop immediately when fewer than eight
lanes are present. Otherwise it processes widths 16, 8, 4, 2 and 1.
The first join at each smaller width is a register merge, subsequent joins
at that width absorb source words. -/
def schedule (xs : List Word) : List Word :=
  if xs.length < 8 then sweep 1 xs
  else sweep 1 (sweep 2 (sweep 4 (sweep 8 (sweep 16 xs))))

theorem schedule_complete (xs : List Word) (hx : 0 < xs.length) :
    ∃ last, schedule xs = [last] ∧ Run xs [last] := by
  have result : Run xs (schedule xs) ∧ 0 < (schedule xs).length ∧ (schedule xs).length < 2 := by
    unfold schedule
    split
    · exact sweep_correct 1 xs (by decide) hx
    · obtain ⟨r16,h16,_⟩ := sweep_correct 16 xs (by decide) hx
      obtain ⟨r8,h8,_⟩ := sweep_correct 8 _ (by decide) h16
      obtain ⟨r4,h4,_⟩ := sweep_correct 4 _ (by decide) h8
      obtain ⟨r2,h2,_⟩ := sweep_correct 2 _ (by decide) h4
      obtain ⟨r1,h1,cap⟩ := sweep_correct 1 _ (by decide) h2
      exact ⟨chain r16 (chain r8 (chain r4 (chain r2 r1))),h1,cap⟩
  cases out : schedule xs with
  | nil => simp [out] at result
  | cons w tail =>
    cases tail with
    | nil => exact ⟨w,rfl,out ▸ result.1⟩
    | cons v more => simp [out] at result; omega

structure Chunk where
  low : List Byte
  high : List Byte
  lowWidth : low.length = 8
  highWidth : high.length = 8

def Chunk.bytes (c : Chunk) := c.low ++ c.high
def Chunk.residue (c : Chunk) := laneRemainder (little c.low) (little c.high)

theorem chunk_step (c : Chunk) (s : Word) :
    c.bytes.foldl byteUpdate s = blocks 1 s ^^^ c.residue := by
  rw [Chunk.bytes, seeded_lane _ _ c.lowWidth c.highWidth]
  simp only [Chunk.residue, laneRemainder, advance_xor, blocks, Nat.mul_one]
  ac_rfl

theorem chunks_correct (cs : List Chunk) (pre : Word) :
    ordered pre (cs.map Chunk.residue) = (cs.flatMap Chunk.bytes).foldl byteUpdate pre := by
  induction cs generalizing pre with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.foldl_append]
    change ordered (blocks 1 pre ^^^ c.residue) _ = _
    rw [chunk_step, ih]

/-- Any finite sequence of certified joins, including repetitions of the native
backedges, followed by the scalar tail, returns the wire CRC for all inputs. -/
theorem wire_result (pre suffix : List Byte) (chunks : List Chunk) (seed last : Word)
    (trace : Run (pre.foldl byteUpdate seed :: chunks.map Chunk.residue) [last]) :
    suffix.foldl byteUpdate last = (pre ++ (chunks.flatMap Chunk.bytes) ++ suffix).foldl byteUpdate seed := by
  rw [final_correct _ _ trace]
  change suffix.foldl byteUpdate (ordered (blocks 1 0 ^^^ _) _) = _
  have zero : blocks 1 (0 : Word) = 0 := by decide +kernel
  have left (x : Word) : (0 : Word) ^^^ x = x := by simp [Word]
  rw [zero, left, chunks_correct, List.foldl_append, List.foldl_append]

/-- The checked schedule terminates with a single serial CRC for every number
of full input words, including zero. -/
theorem complete_wire_result (pre suffix : List Byte) (chunks : List Chunk) (seed : Word) :
    ∃ last, schedule (pre.foldl byteUpdate seed :: chunks.map Chunk.residue) = [last] ∧
      suffix.foldl byteUpdate last = (pre ++ chunks.flatMap Chunk.bytes ++ suffix).foldl byteUpdate seed := by
  obtain ⟨last,finish,trace⟩ := schedule_complete (pre.foldl byteUpdate seed :: chunks.map Chunk.residue) (by simp)
  exact ⟨last,finish,wire_result pre suffix chunks seed last trace⟩

/-- The public wrapper's unsigned SUBS and CMP flags select the zero-span
return or the raw helper on every source-level valid span. -/
theorem wrapper_bounds (p start finish length : Word)
    (orderedSpan : start ≤ finish) (bound : finish ≤ length)
    (valid : p.toNat + length.toNat < 2^64) :
    (finish ≤ start ↔ start = finish) ∧ ¬ length < finish ∧
    (finish - start).toNat = finish.toNat - start.toNat ∧
    (p + start).toNat = p.toNat + start.toNat := by
  have h₁ : start.toNat ≤ finish.toNat := orderedSpan
  have h₂ : finish.toNat ≤ length.toNat := bound
  exact ⟨⟨fun h => BitVec.le_antisymm orderedSpan h,fun h => by subst finish; exact BitVec.le_refl _⟩,
    fun h => by change length.toNat < finish.toNat at h; omega,
    BitVec.toNat_sub_of_le orderedSpan, BitVec.toNat_add_of_lt (by omega)⟩

end Norito.Crc64Schedule
