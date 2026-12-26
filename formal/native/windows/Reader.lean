/- Translation validation for programs whose read count depends on the
   input. A path which used EOF must still cover all possible next bytes.
   A path which returned on bytes alone can discard the entire subtree. -/
import SourceRefinement

namespace Windows.Source.Reader

abbrev Tape := List (Fin 256)

def feed (bound : Nat) := feedBytes (List.replicate bound .eof)

structure Validated (raw : CoreBytes.Bytes) (file : Option Image) (bound : Nat) : Prop where
  admitted : ∃ p, CoreBytes.Projected raw decode p
  correct : ∀ p, CoreBytes.Projected raw decode p → ∀ xs, ∃ n, n ≤ bound ∧
    RefinesEntry p file xs (feed bound xs) n
  traces : ∀ xs k obs,
    Checks file {input := (feed bound xs).input.take k} obs ↔
      ∃ p status final, CoreBytes.Projected raw decode p ∧ Returns p xs status final ∧
        final.reads ≤ k ∧ obs = ⟨[], status, [], []⟩

-- The read bound can differ between translations. Compare corresponding
-- prefixes of their event tapes, even when one supplies more EOF events.
theorem Validated.same_prefixes {raw : CoreBytes.Bytes} {left right : Option Image} {m n : Nat}
    (a : Validated raw left m) (b : Validated raw right n) (xs : Tape) (k : Nat)
    (obs : Observation) :
    Checks left {input := (feed m xs).input.take k} obs ↔
    Checks right {input := (feed n xs).input.take k} obs :=
  (a.traces xs k obs).trans (b.traces xs k obs).symm

-- 'leaf' requires that no EOF was observed. A negative test on a shorter
-- tape is never evidence of blocking. checkTrace uses a completed alternate
-- execution at the last request to prove the exact minimum read count.
def sample (p : Program) (file : Option Image) (bound : Nat) (xs : Tape) (leaf : Bool) : Bool :=
  (evaluate p xs).any fun (status, w) =>
    decide (w.heap = [] ∧ w.reads ≤ bound ∧ (leaf = true → w.reads ≤ xs.length)) &&
    checkTrace file (feed bound xs).input ⟨[], status, [], []⟩ w.reads

private theorem sample_sound {p : Program} {file : Option Image} {bound : Nat}
    {xs : Tape} {leaf : Bool} (ok : sample p file bound xs leaf = true) :
    ∃ n, n ≤ bound ∧ (leaf = true → n ≤ xs.length) ∧ RefinesEntry p file xs (feed bound xs) n := by
  simp only [sample, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨status, final⟩, ran, ⟨empty, le, ready⟩, trace⟩ := ok
  have done : Returns p xs status final := ⟨128, ran⟩
  have same : final = ⟨xs.drop final.reads, [], final.reads⟩ := by
    rw [← done.remaining, ← empty]
  refine ⟨final.reads, le, ready, Agrees.refinement ⟨status, ?_, checkTrace_sound trace⟩⟩
  exact ran.trans (congrArg (fun w => some (status, w)) same)

def Covers (p : Program) (file : Option Image) (bound : Nat) (xs : Tape) : Prop :=
  ∀ tail : Tape, ∃ n, n ≤ bound ∧
    RefinesEntry p file (xs ++ tail) (feed bound (xs ++ tail)) n

private theorem extend {p : Program} {file : Option Image} {bound n : Nat} {xs : Tape}
    (le : n ≤ bound) (fit : n ≤ xs.length) (entry : RefinesEntry p file xs (feed bound xs) n) :
    Covers p file bound xs := by
  intro tail
  refine ⟨n, le, ?_⟩
  have ext := entry.replace_unread fit (xs.drop n ++ tail) (feed bound (xs.drop n ++ tail)).input
  simp only [feed, feedBytes] at ext ⊢
  rw [List.take_append_of_le_length (by simpa using fit), ← List.map_take] at ext
  simp only [← List.append_assoc, ← List.map_append, List.take_append_drop] at ext
  exact ext

theorem leaf {p : Program} {file : Option Image} {bound : Nat} {xs : Tape}
    (ok : sample p file bound xs true = true) : Covers p file bound xs := by
  obtain ⟨_, le, ready, entry⟩ := sample_sound ok
  exact extend le (ready rfl) entry

-- Children may be checked in independent modules. Joining consecutive
-- ranges and requiring the final range 0..256 prevents holes in the cover.
def Range (p : Program) (file : Option Image) (bound : Nat) (xs : Tape) (base count : Nat) : Prop :=
  ∀ b : Fin 256, base ≤ b.val → b.val < base + count → Covers p file bound (xs ++ [b])

theorem join {p : Program} {file : Option Image} {bound : Nat} {xs : Tape} {i m n : Nat}
    (a : Range p file bound xs i m) (b : Range p file bound xs (i+m) n) :
    Range p file bound xs i (m+n) := by
  intro x lo hi
  by_cases h : x.val < i+m
  · exact a x lo h
  · exact b x (by omega) (by omega)

def byte (i : Nat) : Fin 256 := ⟨i % 256, Nat.mod_lt _ (by decide)⟩

theorem single {p : Program} {file : Option Image} {bound i : Nat} {xs : Tape}
    (child : Covers p file bound (xs ++ [byte i])) : Range p file bound xs i 1 := by
  intro b lo hi
  have eq : b = byte i := Fin.ext (by
    unfold byte
    simp only [Nat.mod_eq_of_lt (show i < 256 by omega)]
    omega)
  rw [eq]
  exact child

-- Share the initial segment up to the next request across each batch.
-- A terminal state or exhausted budget cannot be used as a stopping point.
private def seek (p : Image) (s : State) : Nat → Option State
  | 0 => none
  | k+1 =>
    match step p s with
    | some (.inl _) => none
    | some (.inr t) => seek p t k
    | none => some s

private theorem seek_sound {p : Image} {s t : State} {k : Nat} (ok : seek p s k = some t) :
    (∀ obs, ¬Finishes p s obs) ∧
    ∀ tail obs, Finishes (p.appendInput tail) t obs → Finishes (p.appendInput tail) s obs := by
  induction k generalizing s with
  | zero => contradiction
  | succ k ih =>
    unfold seek at ok
    split at ok
    · contradiction
    · rename_i u h
      obtain ⟨blocked, resume⟩ := ih ok
      refine ⟨?_, fun tail o finish => .next (step_append h tail) (resume tail o finish)⟩
      intro o finish
      cases finish with
      | exit last => simp [h] at last
      | next first rest => rw [h] at first; cases first; exact blocked o rest
    · cases ok
      exact ⟨fun o finish => by cases finish <;> simp_all, fun _ _ h => h⟩

private def bytes (xs : Tape) := xs.map (fun b => Input.byte b.val)

private def lastByte (p : Program) (image : Image) (s : State) (bound : Nat) (xs : Tape)
    (b : Fin 256) : Bool :=
  (evaluate p (xs ++ [b])).any fun (status, w) =>
    decide (w.heap = [] ∧ w.reads = xs.length + 1 ∧ w.reads ≤ bound) &&
    decide (run (image.appendInput [.byte b.val]) 4096 s = some ⟨[], status, [], []⟩)

private theorem lastByte_sound {p : Program} {image : Image} {s : State} {bound : Nat} {xs : Tape}
    {b : Fin 256} (stopped : seek {image with scenario := {input := bytes xs}} (initial image) 4096 = some s)
    (ok : lastByte p {image with scenario := {input := bytes xs}} s bound xs b = true) :
    Covers p (some image) bound (xs ++ [b]) := by
  simp only [lastByte, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨status, final⟩, ran, ⟨heap, count, le⟩, runOk⟩ := ok
  change final.reads = xs.length + 1 at count
  obtain ⟨blocked, resume⟩ := seek_sound stopped
  have done : Returns p (xs ++ [b]) status final := ⟨128, ran⟩
  have same : final = ⟨(xs ++ [b]).drop final.reads, [], final.reads⟩ := by
    rw [← done.remaining, ← heap]
  have execution := resume [.byte b.val] _ (run_sound runOk)
  have short : Checks (some image) {input := bytes xs ++ [.byte b.val]} ⟨[], status, [], []⟩ :=
    ⟨image, rfl, execution, fun _ other => unique other execution⟩
  refine extend le (by simp [count]) (Agrees.refinement ⟨status,
    ran.trans (congrArg (fun w => some (status, w)) same), ?_⟩)
  rw [count]
  have len : (bytes xs).length = xs.length := by simp [bytes]
  change ExactPrefix _ {input := bytes (xs ++ [b]) ++ List.replicate bound .eof} _ _
  have append : bytes (xs ++ [b]) = bytes xs ++ [.byte b.val] := by simp [bytes]
  rw [append]
  refine ⟨short.append _, by simp [len], ?_, ?_⟩
  · simp only [List.take_append_of_le_length (show xs.length + 1 ≤
      (bytes xs ++ [Input.byte b.val]).length by simp [len]),
      List.take_of_length_le (show (bytes xs ++ [Input.byte b.val]).length ≤ xs.length + 1 by simp [len])]
    exact short
  · intro k lt obs early
    have fits : k ≤ (bytes xs).length := by omega
    simp only [List.append_assoc, List.take_append_of_le_length fits] at early
    have prior := early.append ((bytes xs).drop k)
    simp only [List.take_append_drop] at prior
    obtain ⟨_, eq, finish, _⟩ := prior
    cases eq
    exact blocked obs finish

def block (p : Program) (file : Option Image) (bound : Nat) (xs : Tape) (base n : Nat) : Bool :=
  file.any fun image =>
    let start := {image with scenario := {input := bytes xs}}
    (seek start (initial image) 4096).any fun s =>
      (List.range n).all fun i => lastByte p start s bound xs (byte (base+i))

theorem leaves {p : Program} {file : Option Image} {bound i n : Nat} {xs : Tape}
    (ok : block p file bound xs i n = true) : Range p file bound xs i n := by
  simp only [block, Option.any_eq_true, List.all_eq_true, List.mem_range] at ok
  obtain ⟨image, rfl, s, stopped, covered⟩ := ok
  intro b lo hi
  have eq : byte (i + (b.val - i)) = b := Fin.ext (by
    simp [byte, Nat.add_sub_of_le lo, Nat.mod_eq_of_lt b.isLt])
  have proof := lastByte_sound stopped (covered (b.val - i) (by omega))
  rwa [eq] at proof

theorem branch {p : Program} {file : Option Image} {bound : Nat} {xs : Tape}
    (eof : sample p file bound xs false = true) (children : Range p file bound xs 0 256) :
    Covers p file bound xs := by
  rintro (_ | ⟨b, tail⟩)
  · obtain ⟨n, le, _, entry⟩ := sample_sound eof
    exact ⟨n, le, by simpa using entry⟩
  · simpa using children b (Nat.zero_le _) b.isLt tail

theorem validate {p : Program} {file : Option Image} {bound depth : Nat}
    {raw : CoreBytes.Bytes} {tree : NativeProof.CoreJson.J}
    (encoded : CoreBytes.encode depth tree = some raw) (decoded : decode tree = some p)
    (coverage : Covers p file bound []) : Validated raw file bound := by
  have model : CoreBytes.Projected raw decode p := ⟨depth, tree, encoded, decoded⟩
  refine ⟨⟨p, model⟩, ?_, ?_⟩
  · intro q h
    cases model.unique h
    exact coverage
  · intro xs k obs
    obtain ⟨n, _, entry⟩ := coverage xs
    change RefinesEntry p file xs (feed bound xs) n at entry
    rw [show ({input := (feed bound xs).input.take k} : Scenario) =
      {feed bound xs with input := (feed bound xs).input.take k} from rfl, entry.prefixes]
    constructor
    · rintro ⟨le, status, done, eq⟩
      exact ⟨p, status, _, model, done, le, eq⟩
    · rintro ⟨q, status, final, h, done, le, eq⟩
      cases model.unique h
      obtain ⟨rfl, _⟩ := entry.sound status final done
      exact ⟨le, status, done, eq⟩

end Windows.Source.Reader
