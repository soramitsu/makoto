import Std

/- Independent byte model of state_rows_query::selection. Counts and cursors
   are naturals. The old request has one position, so sorting is vacuous.
   Model copy loops by replacing a contiguous interval, and the hex loop by
   concatenating the two writes per byte in order. Source-to-model agreement
   and the underlying memory operations are assumptions of this comparison. -/
namespace SingleRow

abbrev Bytes := List UInt8
abbrev Reply := Option Nat × Bytes
def ascii (s : String) : Bytes := s.toList.map (fun c => c.toNat.toUInt8)

def nameByte (c : UInt8) : Bool :=
  let n := c.toNat
  decide (65 ≤ n ∧ n ≤ 90 ∨ 97 ≤ n ∧ n ≤ 122 ∨ 48 ≤ n ∧ n ≤ 57 ∨ n = 95 ∨ n = 46)

abbrev allowed (c : UInt8) : Prop :=
  'A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'Z'.toNat ∨ 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'z'.toNat ∨
  '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat ∨ c.toNat = '_'.toNat ∨ c.toNat = '.'.toNat

theorem names (t : Bytes) : t.all nameByte = true ↔ ∀ c ∈ t, allowed c := by
  simp only [List.all_eq_true, nameByte, decide_eq_true_eq]
  rfl

-- The old batch spelling, expressed using arithmetic high and low digits.
def digit (i : Nat) : UInt8 := (if i < 10 then 48 + i else 87 + i).toUInt8

def hex (key : Bytes) : Bytes :=
  key.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)]

def json (table key : Bytes) : Bytes :=
  ascii "{\"rows\":[{\"table\":\"" ++ table ++ ascii "\",\"key_hex\":\"" ++ hex key ++ ascii "\"}]}"

-- The shared row writer now reads its two input slices separately.
def lookup (i : Nat) : UInt8 := (ascii "0123456789abcdef").getD i 0

def pair (b : UInt8) : Bytes := [lookup (b.toNat >>> 4), lookup (b.toNat &&& 15)]

theorem pair_exact (b : UInt8) : pair b = [digit (b.toNat / 16), digit (b.toNat % 16)] := by
  have alphabet : ∀ i : Fin 16, lookup i.val = digit i.val := by decide
  have hi : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have lo : b.toNat % 16 < 16 := by omega
  rw [pair, Nat.shiftRight_eq_div_pow, show b.toNat &&& 15 = b.toNat % 16 from
    Nat.and_two_pow_sub_one_eq_mod _ 4]
  have high : lookup (b.toNat / 16) = digit (b.toNat / 16) := alphabet ⟨_, hi⟩
  have low : lookup (b.toNat % 16) = digit (b.toNat % 16) := alphabet ⟨_, lo⟩
  rw [show (2 : Nat) ^ 4 = 16 by decide, high, low]

theorem hex_length (key : Bytes) : (hex key).length = 2 * key.length := by
  induction key with
  | nil => rfl
  | cons b key ih =>
    change ([digit (b.toNat / 16), digit (b.toNat % 16)] ++ hex key).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem lowercase (key : Bytes) (c : UInt8) (h : c ∈ hex key) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 ∨ 97 ≤ c.toNat ∧ c.toNat ≤ 102 := by
  have lower (i : Nat) (small : i < 16) :
      48 ≤ (digit i).toNat ∧ (digit i).toNat ≤ 57 ∨
      97 ≤ (digit i).toNat ∧ (digit i).toNat ≤ 102 := by
    have eq : (digit i).toNat = (if i < 10 then 48 + i else 87 + i) % 256 := rfl
    rw [eq]
    split <;> omega
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
  have := b.toNat_lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> exact lower _ (by omega)

theorem json_length (table key : Bytes) :
    (json table key).length = 36 + table.length + 2 * key.length := by
  simp only [json, List.length_append, hex_length]
  rw [show (ascii "{\"rows\":[{\"table\":\"").length = 19 by decide,
      show (ascii "\",\"key_hex\":\"").length = 13 by decide,
      show (ascii "\"}]}").length = 4 by decide]
  omega

def part (out : Bytes) (atPos : Nat) (piece : Bytes) : Bytes :=
  out.take atPos ++ piece ++ out.drop (atPos + piece.length)

def write (table key out : Bytes) : Reply :=
  let pre := ascii "{\"rows\":["
  let row := ascii "{\"table\":\"" ++ table ++ ascii "\",\"key_hex\":\"" ++
    key.flatMap pair ++ ascii "\"}"
  let last := ascii "]}"
  let a := part out 0 pre
  let b := part a pre.length row
  let stop := pre.length + row.length
  (some (stop + last.length), part b stop last)

theorem append_part (out a b : Bytes) :
    part (a ++ out.drop a.length) a.length b =
      (a ++ b) ++ out.drop (a ++ b).length := by
  rw [part, List.take_left, ← List.drop_drop, List.drop_left, List.drop_drop, List.length_append]

theorem write_exact (table key out : Bytes) :
    write table key out = (some (json table key).length,
      json table key ++ out.drop (json table key).length) := by
  have digits : (key.flatMap pair) = hex key := by simp only [hex, funext pair_exact]
  have start (pre : Bytes) : part out 0 pre = pre ++ out.drop pre.length := by simp [part]
  have combine (pre row last : Bytes) :
      part (part (part out 0 pre) pre.length row) (pre.length + row.length) last =
        (pre ++ row ++ last) ++ out.drop (pre ++ row ++ last).length := by
    rw [start, append_part, ← List.length_append, append_part]
  unfold write
  dsimp only
  rw [digits, combine, ← List.length_append, ← List.length_append]
  have headEq : ascii "{\"rows\":[{\"table\":\"" = ascii "{\"rows\":[" ++ ascii "{\"table\":\"" := by decide
  have endEq : ascii "\"}]}" = ascii "\"}" ++ ascii "]}" := by decide
  simp only [json, headEq, endEq, List.append_assoc]

-- A mathematical success condition and the exact result, including the tail.
abbrev fits (table key out : Bytes) (tn kn : Nat) : Prop :=
  1 ≤ tn ∧ tn ≤ 256 ∧ tn ≤ table.length ∧ kn ≤ 4096 ∧ kn ≤ key.length ∧
  36 + tn + 2 * kn ≤ out.length ∧ (table.take tn).all nameByte = true

def expected (table key out : Bytes) (tn kn : Nat) : Reply :=
  if fits table key out tn kn then
    let n := 36 + tn + 2 * kn
    (some n, json (table.take tn) (key.take kn) ++ out.drop n)
  else (none, out)

def direct (table key out : Bytes) (tn kn : Nat) : Reply :=
  if tn = 0 ∨ 256 < tn ∨ table.length < tn ∨ 4096 < kn ∨ key.length < kn then (none, out)
  else if 36 + tn + 2 * kn > out.length ∨ (table.take tn).all nameByte ≠ true then (none, out)
  else write (table.take tn) (key.take kn) out

theorem direct_exact (table key out : Bytes) (tn kn : Nat) :
    direct table key out tn kn = expected table key out tn kn := by
  unfold direct expected fits
  split
  · rw [if_neg (by omega)]
  split
  · rename_i bad
    rw [if_neg (by intro h; rcases bad with short | name
                   · omega
                   · exact name h.2.2.2.2.2.2)]
  rename_i enough
  have ok := not_or.mp enough
  rw [if_pos (by exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      Decidable.byContradiction ok.2⟩), write_exact, json_length, List.length_take, List.length_take,
      Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

-- One measured batch row. mid and stop are request.table_ends[0] and
-- request.key_ends[0]. stop is also the occupied length of the workspace.
def batch (p out : Bytes) (mid stop : Nat) : Reply :=
  let cap := min out.length 65536
  let next := 9 + 25 + mid + 2 * (stop - mid)
  if stop ≤ p.length ∧ 0 < mid ∧ mid ≤ stop ∧ mid ≤ 256 ∧ stop - mid ≤ 4096 ∧
      11 ≤ cap ∧ next ≤ cap ∧ next + 2 ≤ cap ∧ (∀ c ∈ p.take mid, allowed c) then
    let body := json (p.take mid) ((p.drop mid).take (stop - mid))
    (some (next + 2), body ++ out.drop (next + 2))
  else (none, out)

def packed (table key out : Bytes) (tn kn : Nat) : Reply :=
  if 0 < tn ∧ tn ≤ 256 ∧ tn ≤ table.length ∧ kn ≤ 4096 ∧ kn ≤ key.length then
    let stop := tn + kn
    let p := table.take tn ++ (key.take kn ++ List.replicate (4352 - stop) 0)
    batch p out tn stop
  else (none, out)

theorem packed_exact (table key out : Bytes) (tn kn : Nat) :
    packed table key out tn kn = expected table key out tn kn := by
  unfold packed
  split
  · rename_i sizes
    let gap := List.replicate (4352 - (tn + kn)) (0 : UInt8)
    let p := table.take tn ++ (key.take kn ++ gap)
    have ht : (table.take tn).length = tn := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have hk : (key.take kn).length = kn := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have cap : p.length = 4352 := by
      simp only [p, gap, List.length_append, List.length_replicate, ht, hk]
      omega
    have tablePart : p.take tn = table.take tn := by
      simpa only [ht] using (List.take_left (l₁ := table.take tn) (l₂ := key.take kn ++ gap))
    have keyPart : (p.drop tn).take kn = key.take kn := by
      have skip : p.drop tn = key.take kn ++ gap := by
        simpa only [ht] using (List.drop_left (l₁ := table.take tn) (l₂ := key.take kn ++ gap))
      rw [skip]
      simpa only [hk] using (List.take_left (l₁ := key.take kn) (l₂ := gap))
    change batch p out tn (tn + kn) = expected table key out tn kn
    unfold batch expected fits
    dsimp only
    rw [Nat.add_sub_cancel_left, cap, tablePart, keyPart,
        show 9 + 25 + tn + 2 * kn + 2 = 36 + tn + 2 * kn by omega]
    simp only [← names]
    by_cases name : (table.take tn).all nameByte = true
    · simp only [name, and_true]
      split <;> split <;> first | rfl | omega
    · simp [name]
  · unfold expected fits
    rw [if_neg (by omega)]

theorem equivalent (table key out : Bytes) (tn kn : Nat) :
    direct table key out tn kn = packed table key out tn kn := by
  rw [direct_exact, packed_exact]

theorem invalid_name (table key out : Bytes) (tn kn : Nat) (c : UInt8)
    (atName : c ∈ table.take tn) (bad : ¬ allowed c) :
    direct table key out tn kn = (none, out) := by
  rw [direct_exact, expected, if_neg]
  intro h
  exact bad ((names _).mp h.2.2.2.2.2.2 c atName)

theorem refusal (table key out : Bytes) (tn kn : Nat) (dst : Bytes) :
    direct table key out tn kn = (none, dst) ↔ ¬ fits table key out tn kn ∧ dst = out := by
  rw [direct_exact, expected]
  split
  · rename_i good
    simp [good]
  · rename_i bad
    constructor
    · intro eq
      exact ⟨bad, (congrArg Prod.snd eq).symm⟩
    · rintro ⟨_, rfl⟩
      rfl

theorem success (table key out : Bytes) (tn kn n : Nat) (dst : Bytes)
    (ok : direct table key out tn kn = (some n, dst)) :
    n = 36 + tn + 2 * kn ∧ n ≤ 8484 ∧ n ≤ out.length ∧ dst.length = out.length ∧
    dst.take n = json (table.take tn) (key.take kn) ∧ dst.drop n = out.drop n := by
  rw [direct_exact, expected] at ok
  split at ok
  · rename_i good
    unfold fits at good
    simp only [Prod.mk.injEq, Option.some.injEq] at ok
    obtain ⟨size, rfl⟩ := ok
    have length : (json (table.take tn) (key.take kn)).length = n := by
      rw [json_length, List.length_take, List.length_take, Nat.min_eq_left (by omega),
          Nat.min_eq_left (by omega), size]
    refine ⟨size.symm, by omega, by omega, ?_, ?_, ?_⟩
    · rw [List.length_append, length, List.length_drop]
      omega
    · rw [size, ← length, List.take_left]
    · rw [size, ← length, List.drop_left]
  · simp at ok

end SingleRow
