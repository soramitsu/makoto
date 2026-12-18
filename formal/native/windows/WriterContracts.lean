/- Public calls in the Writer fragment. Each theorem executes the function
   selected from the generated program, independently of its private main. -/
import WriterPrograms
import WriterRefinement

namespace Windows.Writer

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

-- Use exactly the initial call frame of execute. Mutable parameters are
-- observed in the returned frame, before the caller's restore.
def invoke (p : Program) (i : Nat) (args : List Value) (fuel : Nat) (out : List Nat) := do
  let fn ← p.functions[i]?.join
  guard (args.length ≤ fn.localCount)
  execute p fuel fn.body (args.map some ++ List.replicate (fn.localCount - args.length) none) out

def PureCall (p : Program) (i : Nat) (args : List Value) (v : Value) : Prop :=
  ∀ out, ∃ fuel after, invoke p i args fuel out = some (v, after, out)

theorem invoke_unique {p : Program} {i : Nat} {args : List Value}
    {m n : Nat} {out : List Nat} {r s : Value × Frame × List Nat}
    (h : invoke p i args m out = some r) (k : invoke p i args n out = some s) : r = s := by
  refine ExtendsResult.unique (run := fun fuel => invoke p i args fuel out) ?_ h k
  intro a b le
  unfold invoke
  exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => execute_extends p le _ _ _

theorem PureCall.unique {p : Program} {i : Nat} {args : List Value} {v : Value}
    (h : PureCall p i args v) {fuel : Nat} {out log : List Nat} {after : Frame} {r : Value}
    (actual : invoke p i args fuel out = some (r, after, log)) : r = v ∧ log = out := by
  obtain ⟨_, _, run⟩ := h out
  obtain ⟨rfl, eq⟩ := Prod.mk.inj (invoke_unique actual run)
  exact ⟨rfl, (Prod.mk.inj eq).2⟩

private theorem checkU (w : Nat) (n : Int) (h : 0 ≤ n ∧ n < 2^w) :
    checked (.u w) n = some (.num n) := by
  have H : (Ty.u w).min ≤ n ∧ n < (Ty.u w).min + 2 ^ (Ty.u w).bits := by
    change (0:Int) ≤ n ∧ n < 0 + 2^w
    simpa only [Int.zero_add] using h
  unfold checked
  rw [guard, if_pos H]
  rfl

-- Reduce concrete statement and local numbers. Supply symbolic guard and
-- arithmetic facts separately so all operand checks stay in the semantics.
local macro "steps" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, id_eq,
      Option.join, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, guard, if_true, if_false, Nat.reduceLeDiff,
      List.cons_append, List.nil_append, List.set_cons_succ, List.set_cons_zero, true_and, and_true,
      decide_true, decide_false, Bool.false_eq_true,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, List.replicate_succ, List.replicate_zero,
      List.mapM_cons, List.mapM_nil, execute, rhs, number, operand, get, set, binary,
      index, array, assign, argument, restore, Ty.bits, Int.toNat_natCast,
      Int.toNat_zero, Int.toNat_one, Int.reduceLT, Int.reduceLE, Int.reducePow, Int.natCast_nonneg,
      show (8:Int).toNat = 8 from rfl, show (255:Int).toNat = 255 from rfl, $hs,*])

def MaskContract (p : Program) (toggle : Nat) : Prop :=
  ∀ x m : Nat, x < 2^32 → m < 2^32 →
    PureCall p toggle [.num x, .num m] (.num (x ^^^ m : Nat))

private theorem toggle_ok (p : Program) (i w : Nat) (hw : w = 32)
    (fn : p.functions[i]?.join = some ⟨3, [
      .bind 2 (.binary .bxor (.u w) (.copy 0) (.copy 1)), .ret (.copy 2)]⟩) :
    MaskContract p i := by
  intro x m hx hm out
  have h := Nat.xor_lt_two_pow hx hm
  refine ⟨2, ?_⟩
  unfold invoke
  rw [fn]
  have c := checkU w ↑(x ^^^ m) (by rw [hw]; omega)
  steps [c]
  exact ⟨_, rfl⟩

theorem mask_contract : MaskContract maskSource 7 :=
  toggle_ok maskSource 7 32 rfl rfl

def CodecContract (p : Program) (encode decode trip : Nat) : Prop :=
  (∀ x : Nat, x < 65536 →
    PureCall p encode [.num x] (.vector [↑(x % 256), ↑(x / 256)])) ∧
  (∀ lo hi : Nat, lo < 256 → hi < 256 →
    PureCall p decode [.vector [lo, hi]] (.num ↑(lo + 256 * hi))) ∧
  (∀ x : Nat, x < 65536 → PureCall p trip [.num x] (.num x))

private def encoder (w : Nat) : Fn := ⟨6, [
  .bind 1 (.binary .band (.u w) (.copy 0) (.num 255)),
  .bind 2 (.cast (.u 8) (.copy 1)),
  .bind 3 (.binary .shr (.u w) (.copy 0) (.num 8)),
  .bind 4 (.cast (.u 8) (.copy 3)),
  .bind 5 (.array [.copy 2, .copy 4]), .ret (.copy 5)]⟩

private def decoder (w : Nat) : Fn := ⟨9, [
  .check 1 0 (.num 0), .bind 2 (.load 0 (some 1)), .bind 3 (.cast (.u w) (.copy 2)),
  .check 4 0 (.num 1), .bind 5 (.load 0 (some 4)), .bind 6 (.cast (.u w) (.copy 5)),
  .bind 7 (.binary .shl (.u w) (.copy 6) (.num 8)),
  .bind 8 (.binary .bor (.u w) (.copy 3) (.copy 7)), .ret (.copy 8)]⟩

private theorem encode_ok (p : Program) (w : Nat) (hw : w = 16)
    (x : Nat) (hx : x < 65536) (out : List Nat) :
    ∃ after, execute p 6 (encoder w).body [some (.num x), none, none, none, none, none] out
      = some (.vector [↑(x % 256), ↑(x / 256)], after, out) := by
  have shr : (x : Int) / 256 = ↑(x / 256) := (Int.natCast_ediv x 256).symm
  have band : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
  have size : 8 < w := by omega
  have a := checkU w ↑(x % 256) (by rw [hw]; omega)
  have b := checkU 8 ↑(x % 256) (by omega)
  have c := checkU w ↑(x / 256) (by rw [hw]; omega)
  have d := checkU 8 ↑(x / 256) (by omega)
  steps [encoder, shr, band, size, a, b, c, d]
  exact ⟨_, rfl⟩

private theorem decode_ok (p : Program) (w : Nat) (hw : w = 16)
    (lo hi : Nat) (hl : lo < 256) (hh : hi < 256) (out : List Nat) :
    ∃ after, execute p 9 (decoder w).body
        [some (.vector [lo, hi]), none, none, none, none, none, none, none, none] out
      = some (.num ↑(lo + 256 * hi), after, out) := by
  have shl : (hi : Int) * 256 = ↑(256 * hi) := by omega
  have bor : lo ||| (256 * hi) = lo + 256 * hi := by
    rw [Nat.or_comm, Nat.add_comm]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 8) hl hi).symm
  have size : 8 < w := by omega
  have a := checkU w lo (by rw [hw]; omega)
  have b := checkU w hi (by rw [hw]; omega)
  have c := checkU w ↑(256 * hi) (by rw [hw]; omega)
  have d := checkU w ↑(lo + 256 * hi) (by rw [hw]; omega)
  steps [decoder, shl, bor, size, a, b, c, d]
  exact ⟨_, rfl⟩

private theorem codec_ok (p : Program) (w : Nat) (hw : w = 16)
    (enc : p.functions[8]?.join = some (encoder w))
    (dec : p.functions[9]?.join = some (decoder w))
    (trip : p.functions[10]?.join = some ⟨5, [
      .call (some 1) 8 [.value (.copy 0)], .bind 2 (.use (.copy 1)),
      .call (some 3) 9 [.value (.copy 2)], .bind 4 (.use (.copy 3)), .ret (.copy 4)]⟩) :
    CodecContract p 8 9 10 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx out
    refine ⟨6, ?_⟩
    unfold invoke
    rw [enc]
    exact encode_ok p w hw x hx out
  · intro lo hi hl hh out
    refine ⟨9, ?_⟩
    unfold invoke
    rw [dec]
    exact decode_ok p w hw lo hi hl hh out
  · intro x hx out
    obtain ⟨a, ha⟩ := encode_ok p w hw x hx out
    obtain ⟨b, hb⟩ := decode_ok p w hw (x % 256) (x / 256) (by omega) (by omega) out
    have ha' := execute_extends p (show 6 ≤ 11 by decide) _ _ _ ha
    rw [Nat.mod_add_div] at hb
    refine ⟨12, ?_⟩
    unfold invoke
    rw [trip]
    simp only [Option.join] at enc dec
    have el : (encoder w).localCount = 6 := rfl
    have dl : (decoder w).localCount = 9 := rfl
    steps [enc, dec, el, dl, ha', hb]
    exact ⟨_, rfl⟩

theorem codec_contract : CodecContract codecSource 8 9 10 :=
  codec_ok codecSource 16 rfl rfl rfl rfl

-- The mutable leading arguments in these routines are the exact slots
-- copied back by restore. The remaining slots are callee temporaries.
def MutCall (p : Program) (i : Nat) (args : List Value) (v : Value) (writes : List Value) : Prop :=
  ∀ out, ∃ fuel tail, invoke p i args fuel out = some (v, writes.map some ++ tail, out)

theorem MutCall.unique {p : Program} {i : Nat} {args writes : List Value} {v : Value}
    (h : MutCall p i args v writes) {fuel : Nat} {out log : List Nat} {after : Frame} {r : Value}
    (actual : invoke p i args fuel out = some (r, after, log)) :
    r = v ∧ log = out ∧ writes.map some <+: after := by
  obtain ⟨_, tail, run⟩ := h out
  obtain ⟨rfl, eq⟩ := Prod.mk.inj (invoke_unique actual run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨rfl, rfl, List.prefix_append _ tail⟩

def U64 (x : Int) : Prop := 0 ≤ x ∧ x < 2^64

def TransferContract (p : Program) (transfer : Nat) : Prop :=
  ∀ x y n : Int, U64 x → U64 y → U64 n →
    ∃ ok : Bool, ∃ a b : Int,
      MutCall p transfer [.num x, .num y, .num n] (.flag ok) [.num a, .num b] ∧
      (ok = true ↔ n ≤ x ∧ y + n < 2^64) ∧
      (ok = true → a = x - n ∧ b = y + n) ∧
      (ok = false → a = x ∧ b = y) ∧ a + b = x + y

private theorem transfer_ok (p : Program) (w : Nat) (hw : w = 64)
    (fn : p.functions[9]?.join = some ⟨10, [
      .bind 3 (.binary .lt (.u w) (.copy 0) (.copy 2)),
      .branch (.copy 3) [.ret (.flag false)] [],
      .bind 4 (.binary .sub (.u w) (.num 18446744073709551615) (.copy 2)),
      .bind 5 (.binary .gt (.u w) (.copy 1) (.copy 4)),
      .branch (.copy 5) [.ret (.flag false)] [],
      .bind 6 (.load 0 none), .bind 7 (.binary .sub (.u w) (.copy 6) (.copy 2)),
      .assign 0 none (.copy 7),
      .bind 8 (.load 1 none), .bind 9 (.binary .add (.u w) (.copy 8) (.copy 2)),
      .assign 1 none (.copy 9), .ret (.flag true)]⟩) :
    TransferContract p 9 := by
  intro x y n hx hy hn
  unfold U64 at *
  have upper := checkU w (18446744073709551615 - n) (by rw [hw]; omega)
  by_cases low : x < n
  · refine ⟨false, x, y, ?_, by simp; omega, by simp, by simp, rfl⟩
    intro out
    refine ⟨3, ?_⟩
    unfold invoke
    rw [fn]
    steps [low]
    exact ⟨_, rfl⟩
  by_cases high : y > 18446744073709551615 - n
  · refine ⟨false, x, y, ?_, by simp; omega, by simp, by simp, rfl⟩
    intro out
    refine ⟨6, ?_⟩
    unfold invoke
    rw [fn]
    steps [low, upper, high]
    exact ⟨_, rfl⟩
  refine ⟨true, x - n, y + n, ?_, by simp; omega, by simp, by simp, by omega⟩
  intro out
  refine ⟨12, ?_⟩
  have debit := checkU w (x - n) (by rw [hw]; omega)
  have credit := checkU w (y + n) (by rw [hw]; omega)
  unfold invoke
  rw [fn]
  steps [low, upper, high, debit, credit]
  exact ⟨_, rfl⟩

theorem transfer_contract : TransferContract transferSource 9 :=
  transfer_ok transferSource 64 rfl rfl

def LedgerContract (p : Program) (transfer : Nat) : Prop :=
  ∀ (xs : List Int) (i j : Nat) (n : Int), (∀ x ∈ xs, U64 x) → xs.length < 2^64 →
    ∀ (hi : i < xs.length) (hj : j < xs.length), i ≠ j → U64 n →
    ∃ (ok : Bool) (ys : List Int),
      MutCall p transfer [.vector xs, .num i, .num j, .num n] (.flag ok) [.vector ys] ∧
      (ok = true ↔ n ≤ xs[i] ∧ xs[j] + n < 2^64) ∧
      (ok = true → ys[i]? = some (xs[i] - n) ∧ ys[j]? = some (xs[j] + n)) ∧
      (ok = false → ys = xs) ∧ (∀ k, k ≠ i → k ≠ j → ys[k]? = xs[k]?) ∧
      ys.length = xs.length ∧ ys.sum = xs.sum

private theorem sum_update (xs : List Int) (i : Nat) (a : Int) (h : i < xs.length) :
    (xs.set i a).sum + xs[i] = xs.sum + a := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have h' : i < xs.length := Nat.lt_of_succ_lt_succ h
      have := ih i h'
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem ledger_ok (p : Program) (w : Nat) (hw : w = 64)
    (fn : p.functions[8]?.join = some ⟨19, [
      .check 4 0 (.copy 1), .bind 5 (.load 0 (some 4)),
      .bind 6 (.binary .lt (.u w) (.copy 5) (.copy 3)), .branch (.copy 6) [.ret (.flag false)] [],
      .check 7 0 (.copy 2), .bind 8 (.load 0 (some 7)),
      .bind 9 (.binary .sub (.u w) (.num 18446744073709551615) (.copy 3)),
      .bind 10 (.binary .gt (.u w) (.copy 8) (.copy 9)), .branch (.copy 10) [.ret (.flag false)] [],
      .check 12 0 (.copy 1), .bind 13 (.load 0 (some 12)),
      .bind 14 (.binary .sub (.u w) (.copy 13) (.copy 3)), .assign 0 (some 12) (.copy 14),
      .check 16 0 (.copy 2), .bind 17 (.load 0 (some 16)),
      .bind 18 (.binary .add (.u w) (.copy 17) (.copy 3)), .assign 0 (some 16) (.copy 18),
      .ret (.flag true)]⟩) :
    LedgerContract p 8 := by
  intro xs i j n valid _ hi hj sep hn
  have hx := valid _ (List.getElem_mem hi)
  have hy := valid _ (List.getElem_mem hj)
  have ix := List.getElem?_eq_getElem hi
  have iy := List.getElem?_eq_getElem hj
  unfold U64 at *
  have upper := checkU w (18446744073709551615 - n) (by rw [hw]; omega)
  by_cases low : xs[i] < n
  · refine ⟨false, xs, ?_, by simp; omega, by simp, by simp, by simp, rfl, rfl⟩
    intro out
    refine ⟨5, ?_⟩
    unfold invoke
    rw [fn]
    steps [hi, ix, low]
    exact ⟨_, rfl⟩
  by_cases high : xs[j] > 18446744073709551615 - n
  · refine ⟨false, xs, ?_, by simp; omega, by simp, by simp, by simp, rfl, rfl⟩
    intro out
    refine ⟨10, ?_⟩
    unfold invoke
    rw [fn]
    steps [hi, hj, ix, iy, low, upper, high]
    exact ⟨_, rfl⟩
  let tmp := xs.set i (xs[i] - n)
  have bound : j < tmp.length := by simpa [tmp]
  refine ⟨true, tmp.set j (xs[j] + n), ?_, by simp; omega, ?_, by simp, ?_, by simp [tmp], ?_⟩
  · intro out
    refine ⟨18, ?_⟩
    have debit := checkU w (xs[i] - n) (by rw [hw]; omega)
    have credit := checkU w (xs[j] + n) (by rw [hw]; omega)
    unfold invoke
    rw [fn]
    steps [hi, hj, ix, iy, low, upper, high, debit, credit, List.length_set, List.getElem?_set_ne sep]
    exact ⟨_, rfl⟩
  · intro _
    rw [List.getElem?_set_ne sep.symm, List.getElem?_set_self bound]
    exact ⟨List.getElem?_set_self hi, rfl⟩
  · intro k left right
    rw [List.getElem?_set_ne right.symm, List.getElem?_set_ne left.symm]
  · have first := sum_update xs i (xs[i] - n) hi
    have second := sum_update tmp j (xs[j] + n) bound
    rw [show tmp[j] = xs[j] from List.getElem_set_ne sep bound] at second
    unfold tmp at *
    omega

theorem ledger_contract : LedgerContract ledgerSource 8 :=
  ledger_ok ledgerSource 64 rfl rfl

def FillContract (p : Program) (fill : Nat) : Prop :=
  ∀ (xs : List Int) (lo hi : Nat) (v : Int), lo ≤ hi → hi ≤ xs.length → xs.length < 2^64 →
    ∃ ys : List Int, MutCall p fill [.vector xs, .num lo, .num hi, .num v] .unit [.vector ys] ∧
      ys.length = xs.length ∧ (∀ k, lo ≤ k → k < hi → ys[k]? = some v) ∧
      ∀ k, k < lo ∨ hi ≤ k → ys[k]? = xs[k]?

private def fillLoop (w : Nat) : Stmt :=
  .loop [.bind 5 (.binary .lt (.u w) (.copy 4) (.copy 2))] (.copy 5)
    [.check 6 0 (.copy 4), .assign 0 (some 6) (.copy 3), .bind 7 (.load 4 none),
     .bind 8 (.binary .add (.u w) (.copy 7) (.num 1)), .assign 4 none (.copy 8)]

private theorem fill_loop (p : Program) (w : Nat) (hw : w = 64)
    (v : Int) (lo hi i : Nat) (xs : List Int) (le : i ≤ hi) (bound : hi ≤ xs.length)
    (fits : xs.length < 2^64) :
    ∃ ys : List Int, (∀ (a b c d : Option Value) (out : List Nat), ∃ fuel tail,
        execute p fuel [fillLoop w, .ret .unit]
          [some (.vector xs), some (.num lo), some (.num hi), some (.num v), some (.num i),
           a, b, c, d] out = some (.unit, some (.vector ys) :: tail, out)) ∧
      ys.length = xs.length ∧ (∀ k, i ≤ k → k < hi → ys[k]? = some v) ∧
      ∀ k, k < i ∨ hi ≤ k → ys[k]? = xs[k]? := by
  by_cases done : i = hi
  · subst i
    refine ⟨xs, ?_, rfl, by intro k; omega, by simp⟩
    intro a b c d out
    have stop : ¬(hi : Int) < hi := by omega
    refine ⟨4, ?_⟩
    steps [fillLoop, stop]
    exact ⟨_, rfl⟩
  have next : i+1 ≤ hi := by omega
  have idx : i < xs.length := by omega
  obtain ⟨ys, run, len, wrote, kept⟩ := fill_loop p w hw v lo hi (i+1) (xs.set i v)
      next (by simpa) (by simpa)
  refine ⟨ys, ?_, by simpa using len, ?_, ?_⟩
  · intro a b c d out
    obtain ⟨fuel, tail, h⟩ := run (some (.flag true)) (some (.num i)) (some (.num i))
      (some (.num ↑(i+1))) out
    refine ⟨fuel+8, tail, ?_⟩
    have go : (i : Int) < hi := by omega
    have inc := checkU w (↑i + 1) (by rw [hw]; omega)
    steps [fillLoop, go, idx, inc]
    exact h
  · intro k low high
    by_cases eq : i = k
    · subst k
      rw [kept _ (by omega), List.getElem?_set_self idx]
    exact wrote k (by omega) high
  · intro k outside
    rw [kept k (by omega), List.getElem?_set_ne (by omega)]
termination_by hi - i

private theorem fill_ok (p : Program) (w : Nat) (hw : w = 64)
    (fn : p.functions[9]?.join = some ⟨9, [
      .bind 4 (.use (.copy 1)), fillLoop w, .ret .unit]⟩) :
    FillContract p 9 := by
  intro xs lo hi v le bound fits
  obtain ⟨ys, run, len, wrote, kept⟩ := fill_loop p w hw v lo hi lo xs le bound fits
  refine ⟨ys, ?_, len, wrote, kept⟩
  intro out
  obtain ⟨fuel, tail, h⟩ := run none none none none out
  refine ⟨fuel+1, tail, ?_⟩
  unfold invoke
  rw [fn]
  steps []
  exact h

theorem fill_contract : FillContract fillSource 9 :=
  fill_ok fillSource 64 rfl rfl

def Sorted (xs : List Int) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j]

def Found (xs : List Int) (target : Int) (r : Option Int) : Prop :=
  match r with
  | none => ∀ i : Nat, xs[i]? ≠ some target
  | some k => ∃ j : Nat, k = ↑j ∧ j < xs.length ∧ xs[j]? = some target

def SearchContract (p : Program) (search : Nat) : Prop :=
  ∀ (xs : List Int) (target : Int), Sorted xs → xs.length < 2^64 →
    ∃ r, PureCall p search [.vector xs, .num target] (.optional r) ∧ Found xs target r

private def searchLoop (w : Nat) : Stmt :=
  .loop [.bind 4 (.binary .lt (.u w) (.copy 2) (.copy 3))] (.copy 4)
    [.bind 5 (.binary .sub (.u w) (.copy 3) (.copy 2)),
     .bind 6 (.binary .div (.u w) (.copy 5) (.num 2)),
     .bind 7 (.binary .add (.u w) (.copy 2) (.copy 6)),
     .check 8 0 (.copy 7), .bind 9 (.load 0 (some 8)),
     .bind 10 (.binary .lt (.u 32) (.copy 9) (.copy 1)),
     .branch (.copy 10)
       [.bind 11 (.binary .add (.u w) (.copy 7) (.num 1)), .assign 2 none (.copy 11)]
       [.bind 12 (.binary .gt (.u 32) (.copy 9) (.copy 1)),
        .branch (.copy 12) [.assign 3 none (.copy 7)] [.bind 13 (.someVal (.copy 7)), .ret (.copy 13)]]]

private theorem search_loop (p : Program) (w : Nat) (hw : w = 64)
    (xs : List Int) (target : Int) (sorted : Sorted xs) (fits : xs.length < 2^64)
    (lo hi : Nat) (le : lo ≤ hi) (bound : hi ≤ xs.length)
    (inside : ∀ k, xs[k]? = some target → lo ≤ k ∧ k < hi) :
    ∃ r, Found xs target r ∧
      ∀ (a b c d e f g h i j k : Option Value) (out : List Nat), ∃ fuel after,
        execute p fuel [searchLoop w, .bind 14 (.use .absent), .ret (.copy 14)]
          [some (.vector xs), some (.num target), some (.num lo), some (.num hi),
           a, b, c, d, e, f, g, h, i, j, k] out = some (.optional r, after, out) := by
  by_cases done : lo = hi
  · refine ⟨none, ?_, ?_⟩
    · intro k eq
      have := inside k eq
      omega
    intro a b c d e f g h i j k out
    have stop : ¬(lo : Int) < hi := by omega
    refine ⟨5, ?_⟩
    steps [searchLoop, stop]
    exact ⟨_, rfl⟩
  let mid := lo + (hi - lo) / 2
  have midlo : lo ≤ mid := by unfold mid; omega
  have midhi : mid < hi := by unfold mid; omega
  have idx : mid < xs.length := by omega
  have go : (lo : Int) < hi := by omega
  have sub := checkU w (↑hi - ↑lo) (by rw [hw]; omega)
  have half : (↑hi - ↑lo : Int).tdiv 2 = ↑((hi - lo) / 2) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  have div := checkU w ↑((hi - lo) / 2) (by rw [hw]; omega)
  have sum : (↑lo + ↑((hi - lo) / 2) : Int) = ↑mid := by unfold mid; omega
  have add := checkU w ↑mid (by rw [hw]; omega)
  have atmid := List.getElem?_eq_getElem idx
  have safe : (2 : Int) ≠ 0 ∧ ¬((↑hi - ↑lo : Int) = (Ty.u w).min ∧ (2 : Int) = -1) := by omega
  by_cases low : xs[mid] < target
  · have keep : ∀ k, xs[k]? = some target → mid + 1 ≤ k ∧ k < hi := by
      intro k eq
      obtain ⟨_, kh⟩ := inside k eq
      obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp eq
      by_cases before : k ≤ mid
      · have := sorted k mid hk idx before
        omega
      omega
    obtain ⟨r, ok, run⟩ := search_loop p w hw xs target sorted fits (mid+1) hi midhi bound keep
    refine ⟨r, ok, ?_⟩
    intro a b c d e f g h i j k out
    obtain ⟨fuel, after, result⟩ := run (some (.flag true)) (some (.num (↑hi - ↑lo)))
      (some (.num ↑((hi-lo)/2))) (some (.num mid)) (some (.num mid)) (some (.num xs[mid]))
      (some (.flag true)) (some (.num (↑mid + 1))) i j k out
    have inc := checkU w (↑mid + 1) (by rw [hw]; omega)
    refine ⟨fuel+12, after, ?_⟩
    steps [searchLoop, go, sub, if_pos safe, half, div, sum, add, idx, atmid, low, inc]
    exact result
  by_cases high : xs[mid] > target
  · have keep : ∀ k, xs[k]? = some target → lo ≤ k ∧ k < mid := by
      intro k eq
      obtain ⟨lk, _⟩ := inside k eq
      obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp eq
      by_cases before : mid ≤ k
      · have := sorted mid k idx hk before
        omega
      omega
    obtain ⟨r, ok, run⟩ := search_loop p w hw xs target sorted fits lo mid midlo (by omega) keep
    refine ⟨r, ok, ?_⟩
    intro a b c d e f g h i j k out
    obtain ⟨fuel, after, result⟩ := run (some (.flag true)) (some (.num (↑hi - ↑lo)))
      (some (.num ↑((hi-lo)/2))) (some (.num mid)) (some (.num mid)) (some (.num xs[mid]))
      (some (.flag false)) h (some (.flag true)) j k out
    refine ⟨fuel+13, after, ?_⟩
    steps [searchLoop, go, sub, if_pos safe, half, div, sum, add, idx, atmid, low, high]
    exact result
  refine ⟨some ↑mid, ⟨mid, rfl, idx, ?_⟩, ?_⟩
  · rw [atmid, show xs[mid] = target by omega]
  intro a b c d e f g h i j k out
  refine ⟨14, ?_⟩
  steps [searchLoop, go, sub, if_pos safe, half, div, sum, add, idx, atmid, low, high]
  exact ⟨_, rfl⟩
termination_by hi - lo

private theorem search_ok (p : Program) (w : Nat) (hw : w = 64)
    (fn : p.functions[10]?.join = some ⟨15, [
      .bind 2 (.use (.num 0)), .bind 3 (.len 0), searchLoop w,
      .bind 14 (.use .absent), .ret (.copy 14)]⟩) :
    SearchContract p 10 := by
  intro xs target sorted fits
  obtain ⟨r, ok, run⟩ := search_loop p w hw xs target sorted fits 0 xs.length (by omega)
    (by omega) (fun k eq => ⟨by omega, by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp eq; exact h⟩)
  refine ⟨r, ?_, ok⟩
  intro out
  obtain ⟨fuel, after, result⟩ := run none none none none none none none none none none none out
  refine ⟨fuel+2, after, ?_⟩
  unfold invoke
  rw [fn]
  steps []
  exact result

theorem search_contract : SearchContract searchSource 10 :=
  search_ok searchSource 64 rfl rfl

def I32 (x : Int) : Prop := -2147483648 ≤ x ∧ x < 2147483648

def Defined (x y : Int) : Prop := y ≠ 0 ∧ ¬(x = -2147483648 ∧ y = -1)

def Quotient (x y : Int) := if x ≥ 0 then x / y else -(-x / y)

def DivremContract (p : Program) (quot rem : Nat) : Prop :=
  ∀ x y : Int, I32 x → I32 y →
    (Defined x y →
      PureCall p quot [.num x, .num y] (.optional (some (Quotient x y))) ∧
      PureCall p rem [.num x, .num y] (.optional (some (x - Quotient x y * y)))) ∧
    (¬Defined x y →
      PureCall p quot [.num x, .num y] (.optional none) ∧
      PureCall p rem [.num x, .num y] (.optional none))

private theorem tdiv_spec (x y : Int) : x.tdiv y = Quotient x y := by
  unfold Quotient
  split
  · exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  · rw [← Int.tdiv_eq_ediv_of_nonneg (a := -x) (by omega), Int.neg_tdiv, Int.neg_neg]

private theorem tmod_spec (x y : Int) : x.tmod y = x - Quotient x y * y := by
  rw [Int.tmod_def, tdiv_spec, Int.mul_comm]

private theorem div_fits (x y : Int) (hx : I32 x) (safe : Defined x y) :
    I32 (x.tdiv y) := by
  unfold I32 at *
  unfold Defined at safe
  by_cases pos : y = 1
  · subst y
    rwa [Int.tdiv_one]
  by_cases neg : y = -1
  · subst y
    rw [Int.tdiv_neg, Int.tdiv_one]
    omega
  by_cases zero : x = 0
  · subst x
    rw [Int.zero_tdiv]
    omega
  have h : (x.tdiv y).natAbs < x.natAbs := by
    rw [Int.natAbs_tdiv]
    exact Nat.div_lt_self (by omega) (by omega)
  omega

private theorem rem_fits (x y : Int) (hy : I32 y) (safe : Defined x y) :
    I32 (x.tmod y) := by
  unfold I32 at *
  unfold Defined at safe
  have h : (x.tmod y).natAbs < y.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  omega

private theorem checkI (w : Nat) (hw : w = 32) (n : Int) (h : I32 n) :
    checked (.i w) n = some (.num n) := by
  have H : (Ty.i w).min ≤ n ∧ n < (Ty.i w).min + 2 ^ (Ty.i w).bits := by
    subst w
    exact h
  unfold checked
  rw [guard, if_pos H]
  rfl

private def quotientBody (w : Nat) : Fn := ⟨10, [
  .bind 2 (.binary .eq (.i w) (.copy 1) (.num 0)),
  .branch (.copy 2) [.bind 3 (.use .absent), .ret (.copy 3)] [],
  .bind 4 (.binary .eq (.i w) (.copy 0) (.num (-2147483648))),
  .branch (.copy 4) [.bind 6 (.binary .eq (.i w) (.copy 1) (.num (-1))), .bind 5 (.use (.copy 6))]
    [.bind 5 (.use (.flag false))],
  .branch (.copy 5) [.bind 7 (.use .absent), .ret (.copy 7)] [],
  .bind 8 (.binary .div (.i w) (.copy 0) (.copy 1)), .bind 9 (.someVal (.copy 8)), .ret (.copy 9)]⟩

private def remainderBody (w : Nat) : Fn := ⟨9, [
  .bind 2 (.binary .eq (.i w) (.copy 1) (.num 0)),
  .branch (.copy 2) [.bind 3 (.use (.flag true))]
    [.bind 4 (.binary .eq (.i w) (.copy 0) (.num (-2147483648))),
     .branch (.copy 4) [.bind 6 (.binary .eq (.i w) (.copy 1) (.num (-1))), .bind 5 (.use (.copy 6))]
       [.bind 5 (.use (.flag false))], .bind 3 (.use (.copy 5))],
  .branch (.copy 3) [.bind 7 (.use .absent)]
    [.bind 8 (.binary .rem (.i w) (.copy 0) (.copy 1)), .bind 7 (.someVal (.copy 8))],
  .ret (.copy 7)]⟩

private theorem divrem_ok (p : Program) (w : Nat) (hw : w = 32)
    (q : p.functions[9]?.join = some (quotientBody w))
    (r : p.functions[10]?.join = some (remainderBody w)) :
    DivremContract p 9 10 := by
  intro x y hx hy
  constructor
  · intro safe
    have guardOK : y ≠ 0 ∧ ¬(x = (Ty.i w).min ∧ y = -1) := by subst w; exact safe
    have div := checkI w hw _ (div_fits x y hx safe)
    have rem := checkI w hw _ (rem_fits x y hy safe)
    have nz := safe.1
    have nmin := safe.2
    rw [← tmod_spec, ← tdiv_spec]
    constructor
    · intro out
      refine ⟨10, ?_⟩
      unfold invoke
      rw [q]
      by_cases min : x = -2147483648
      · have n1 : y ≠ -1 := by omega
        steps [quotientBody, beq_iff_eq, if_neg nz, if_pos min, if_neg n1, if_pos guardOK, div]
        exact ⟨_, rfl⟩
      steps [quotientBody, beq_iff_eq, if_neg nz, if_neg min, if_pos guardOK, div]
      exact ⟨_, rfl⟩
    · intro out
      refine ⟨11, ?_⟩
      unfold invoke
      rw [r]
      by_cases min : x = -2147483648
      · have n1 : y ≠ -1 := by omega
        steps [remainderBody, beq_iff_eq, if_neg nz, if_pos min, if_neg n1, if_pos guardOK, rem]
        exact ⟨_, rfl⟩
      steps [remainderBody, beq_iff_eq, if_neg nz, if_neg min, if_pos guardOK, rem]
      exact ⟨_, rfl⟩
  · intro bad
    unfold Defined at bad
    by_cases zero : y = 0
    · subst y
      constructor
      · intro out
        refine ⟨4, ?_⟩
        unfold invoke
        rw [q]
        steps [quotientBody, beq_self_eq_true]
        exact ⟨_, rfl⟩
      · intro out
        refine ⟨6, ?_⟩
        unfold invoke
        rw [r]
        steps [remainderBody, beq_self_eq_true]
        exact ⟨_, rfl⟩
    have min : x = -2147483648 := by omega
    have neg : y = -1 := by omega
    subst x y
    constructor
    · intro out
      refine ⟨9, ?_⟩
      unfold invoke
      rw [q]
      steps [quotientBody, beq_self_eq_true, show ((-1 : Int) == 0) = false from rfl]
      exact ⟨_, rfl⟩
    · intro out
      refine ⟨10, ?_⟩
      unfold invoke
      rw [r]
      steps [remainderBody, beq_self_eq_true, show ((-1 : Int) == 0) = false from rfl]
      exact ⟨_, rfl⟩

theorem divrem_contract : DivremContract divremSource 9 10 :=
  divrem_ok divremSource 32 rfl rfl rfl

-- A compiler hardcoding the sample's mask would pass its private entry.
-- The all-input contract detects it even though the two displays coincide.
private def hardcoded : Program :=
  { maskSource with functions := maskSource.functions.set 7 (some ⟨3, [
    .bind 2 (.binary .bxor (.u 32) (.copy 0) (.num 255)), .ret (.copy 2)]⟩) }

example : evaluate hardcoded = evaluate maskSource := by decide +kernel

example : ¬MaskContract hardcoded 7 := by
  intro ok
  have call := ok 0 0 (by decide) (by decide)
  have actual : invoke hardcoded 7 [.num 0, .num 0] 2 [] =
      some (.num 255, [some (.num 0), some (.num 0), some (.num 255)], []) := rfl
  have wrong := (call.unique actual).1
  exact (by decide : (255 : Int) ≠ 0) (Value.num.inj wrong)

-- A successful transfer cannot merely report success and return the
-- original slots. Test equality at the entire-balance boundary.
private def skippedDebit : Program :=
  { transferSource with
    functions := transferSource.functions.set 9 (some ⟨3, [.ret (.flag true)]⟩) }

example : ¬TransferContract skippedDebit 9 := by
  intro ok
  obtain ⟨result, x, y, call, _, effects, _⟩ :=
    ok 7 2 7 (by unfold U64; decide) (by unfold U64; decide) (by unfold U64; decide)
  have actual : invoke skippedDebit 9 [.num 7, .num 2, .num 7] 1 [] =
      some (.flag true, [some (.num 7), some (.num 2), some (.num 7)], []) := rfl
  obtain ⟨eq, _, tail, frame⟩ := call.unique actual
  have zero := (effects (Value.flag.inj eq).symm).1
  simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq,
    Value.num.injEq] at frame
  omega

end Windows.Writer
