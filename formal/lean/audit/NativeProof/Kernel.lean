import audit.NativeProof.Limbs
import audit.NativeProof.Logic

namespace NativeProof.Limbs

/-- An unsigned value added at a limb offset. Carry out of the register
returns none. Unchanged digits before the offset retain their positions. -/
def addAt : List Nat → Nat → Nat → Option (List Nat)
  | ds, 0, v =>
    let (out, carryOut) := carry ds v
    if carryOut = 0 then some out else none
  | d :: ds, j+1, v => (addAt ds j v).map (d :: ·)
  | [], _+1, v => if v = 0 then some [] else none

theorem addAt_exact (ds out : List Nat) (j v : Nat) (ok : addAt ds j v = some out) :
    eval out = eval ds + base^j * v := by
  induction j generalizing ds out with
  | zero =>
    simp only [addAt] at ok
    split at ok
    next h =>
      cases ok
      simpa [h] using carry_value ds v
    next => contradiction
  | succ j ih =>
    cases ds with
    | nil =>
      simp only [addAt] at ok
      split at ok
      next h => cases ok; simp [h, eval]
      next => contradiction
    | cons d ds =>
      simp only [addAt, Option.map_eq_some_iff] at ok
      obtain ⟨tail, htail, hout⟩ := ok
      subst out
      rw [eval, ih _ _ htail, Nat.mul_add, eval, Nat.pow_succ,
        Nat.mul_comm (base^j) base, Nat.mul_assoc, Nat.add_assoc]

abbrev Terms := List (Nat × Nat)
def applyTerms (ds : List Nat) : Terms → Option (List Nat)
  | [] => some ds
  | (j,v) :: rest => (addAt ds j v).bind (fun out => applyTerms out rest)

def contribution : Terms → Nat
  | [] => 0
  | (j,v) :: rest => base^j*v + contribution rest

theorem applyTerms_exact (ts : Terms) (before after : List Nat) (ok : applyTerms before ts = some after) :
    eval after = eval before + contribution ts := by
  induction ts generalizing before after with
  | nil => cases ok; simp [contribution]
  | cons p ts ih =>
    obtain ⟨j,v⟩ := p
    simp only [applyTerms, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, hm, hf⟩ := ok
    rw [ih _ _ hf, addAt_exact _ _ _ _ hm, contribution, Nat.add_assoc]

/-- These are the offsets, products and specialized weight-one case in
add_product. Zero terms have zero contribution, whether skipped or executed. -/
def productTerms (lo hi w : Nat) : Terms :=
  if w = 1 then [(0, lo), (2, hi)] else
  let l := w % base
  let h := w / base
  [(0, lo % base*l), (1, lo % base*h),
   (1, lo / base*l), (2, lo / base*h),
   (2, hi % base*l), (3, hi % base*h),
   (3, hi / base*l), (4, hi / base*h)]

theorem productTerms_value (lo hi w : Nat) :
    contribution (productTerms lo hi w) = (lo + 2^64 * hi) * w := by
  by_cases h : w = 1
  · subst w
    simp [productTerms, contribution, base]
  · simp only [productTerms, if_neg h, contribution]
    rw [← product_value]
    generalize lo % base = a; generalize lo / base = b
    generalize hi % base = c; generalize hi / base = d
    generalize w % base = e; generalize w / base = f
    grind

theorem addProduct_exact (lo hi w : Nat) (before after : List Nat)
    (ok : applyTerms before (productTerms lo hi w) = some after) :
    eval after = eval before + (lo + 2^64 * hi) * w := by
  rw [applyTerms_exact _ _ _ ok, productTerms_value]

theorem carry_shape (ds : List Nat) (v : Nat) :
    (carry ds v).1.length = ds.length ∧ Normal (carry ds v).1 := by
  induction ds generalizing v with
  | nil => simp [carry, Normal]
  | cons d ds ih =>
    let next := d + v % base
    have ht := ih (v / base + next / base)
    change List.length (next % base :: _) = _ ∧ Normal (next % base :: _)
    exact ⟨congrArg Nat.succ ht.1, by
      intro n hn
      rcases List.mem_cons.mp hn with rfl | tail
      · exact Nat.mod_lt _ (by decide)
      · exact ht.2 n tail⟩

structure Shape (ds : List Nat) : Prop where
  length : ds.length = 7
  normal : Normal ds

private theorem addAt_shape (ds out : List Nat) (j v : Nat)
    (initial : Normal ds) (ok : addAt ds j v = some out) :
    out.length = ds.length ∧ Normal out := by
  induction j generalizing ds out with
  | zero =>
    simp only [addAt] at ok
    split at ok
    next => cases ok; exact carry_shape ds v
    next => contradiction
  | succ j ih =>
    cases ds with
    | nil =>
      simp only [addAt] at ok
      split at ok
      next => cases ok; exact ⟨rfl, initial⟩
      next => contradiction
    | cons d ds =>
      simp only [addAt, Option.map_eq_some_iff] at ok
      obtain ⟨tail, htail, hout⟩ := ok
      subst out
      obtain ⟨size, ht⟩ := ih ds tail (by intro x hx; exact initial x (List.mem_cons_of_mem _ hx)) htail
      exact ⟨congrArg Nat.succ size, by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | inside
        · exact initial x (by simp)
        · exact ht x inside⟩

theorem applyTerms_shape (ts : Terms) (before after : List Nat)
    (shape : Shape before) (ok : applyTerms before ts = some after) : Shape after := by
  induction ts generalizing before after with
  | nil => cases ok; exact shape
  | cons p ts ih =>
    obtain ⟨j,v⟩ := p
    simp only [applyTerms, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, hm, hf⟩ := ok
    obtain ⟨size, normal⟩ := addAt_shape _ _ _ _ shape.normal hm
    exact ih mid after ⟨size.trans shape.length, normal⟩ hf

def zero : List Nat := List.replicate 7 0

structure Bucket where
  limbs : List Nat
  short : Nat
  wide : Bool

def Bucket.total (b : Bucket) := eval b.limbs + b.short
def Bucket.valid (b : Bucket) : Prop := Shape b.limbs ∧ (b.wide = false → eval b.limbs = 0)

def empty : Bucket := ⟨zero, 0, false⟩
theorem empty_valid : empty.valid := by
  refine ⟨⟨rfl, ?_⟩, by intro _; rfl⟩
  intro a ha
  change a ∈ List.replicate 7 0 at ha
  have : a = 0 := (List.mem_replicate.mp ha).2
  subst a; decide

def addCell (b : Bucket) (c : Cell) (w : Nat) : Option Bucket :=
  if c.hi = 0 ∧ c.lo ≤ 0xffffffff ∧ w ≤ 0xffff then
    some { b with short := b.short + c.lo * w }
  else if c.lo = 0 ∧ c.hi = 0 then some b
  else (applyTerms b.limbs (productTerms c.lo c.hi w)).map (fun ds => ⟨ds, b.short, true⟩)

theorem addCell_correct {b out : Bucket} {c : Cell} {w : Nat}
    (valid : b.valid) (ok : addCell b c w = some out) :
    out.valid ∧ out.total = b.total + w*c.magnitude := by
  unfold addCell at ok
  split at ok
  next short =>
    cases ok
    exact ⟨valid, by simp [Bucket.total, Cell.magnitude, short.1, Nat.mul_comm, Nat.add_assoc]⟩
  next =>
    split at ok
    next zero =>
      cases ok
      simp [Cell.magnitude, zero.1, zero.2, valid]
    next =>
      obtain ⟨next, hn, rfl⟩ := Option.map_eq_some_iff.mp ok
      have hv := addProduct_exact _ _ _ _ _ hn
      refine ⟨⟨applyTerms_shape _ _ _ valid.1 hn, by simp⟩, ?_⟩
      simp only [Bucket.total, hv, Cell.magnitude]
      rw [Nat.mul_comm w]
      omega

/-- The two sign buckets receive their assigned subsequences in original
row order; operations on the opposing bucket leave this bucket untouched. -/
def accumulate (side : Bool) (col : Nat) (b : Bucket) : Wire → Option Bucket
  | [] => some b
  | (w,r) :: tail =>
    if (r col).negative = side ∧ w ≠ 0 then
      (addCell b (r col) w).bind (fun next => accumulate side col next tail)
    else accumulate side col b tail

theorem accumulate_correct (rs : Wire) (side : Bool) (col : Nat) (b out : Bucket)
    (valid : b.valid) (ok : accumulate side col b rs = some out) :
    out.valid ∧ out.total = b.total + subtotal side rs col := by
  induction rs generalizing b out with
  | nil => cases ok; simp [valid, subtotal]
  | cons p rs ih =>
    obtain ⟨w,r⟩ := p
    unfold accumulate at ok
    split at ok
    next hit =>
      obtain ⟨next, hn, ht⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨vn, en⟩ := addCell_correct valid hn
      obtain ⟨vo, eo⟩ := ih next out vn ht
      exact ⟨vo, by simp [eo, en, subtotal, hit.1, Nat.add_assoc]⟩
    next skip =>
      obtain ⟨vo, eo⟩ := ih b out valid ok
      refine ⟨vo, ?_⟩
      by_cases sign : (r col).negative = side
      · have hz : w = 0 := by by_cases zero : w = 0 <;> first | exact zero | exact False.elim (skip ⟨sign,zero⟩)
        simp [eo, subtotal, sign, hz]
      · simp [eo, subtotal, sign]

def compareColumn (col : Nat) (p n : Bucket) : Bool :=
  if !p.wide && !n.wide then
    if col = 0 then p.short < n.short else p.short = n.short
  else match addAt p.limbs 0 p.short, addAt n.limbs 0 n.short with
    | some ps, some ns => if col = 0 then greater ns.reverse ps.reverse else ns == ps
    | _, _ => false

theorem compareColumn_sound (col : Nat) (p n : Bucket) (pv : p.valid) (nv : n.valid)
    (ok : compareColumn col p n = true) :
    if col = 0 then p.total < n.total else p.total = n.total := by
  unfold compareColumn at ok
  split at ok
  next small =>
    have ⟨hp,hn⟩ : p.wide = false ∧ n.wide = false := by simpa using small
    simp only [Bucket.total, pv.2 hp, nv.2 hn, Nat.zero_add]
    by_cases first : col = 0 <;> simp_all
  next =>
    split at ok
    next ps ns pAdd nAdd =>
      have hp := addAt_exact _ _ _ _ pAdd
      have hn := addAt_exact _ _ _ _ nAdd
      simp only [Nat.pow_zero, Nat.one_mul] at hp hn
      change eval ps = p.total at hp
      change eval ns = n.total at hn
      rw [← hp, ← hn]
      split
      next first =>
        rw [if_pos first] at ok
        have sp := addAt_shape _ _ _ _ pv.1.normal pAdd
        have sn := addAt_shape _ _ _ _ nv.1.normal nAdd
        have eqLen : ns.reverse.length = ps.reverse.length := by
          simp [sn.1, sp.1, pv.1.length, nv.1.length]
        have compared := greater_true _ _ eqLen (by simpa [Normal] using sp.2) ok
        simpa [high_reverse] using compared
      next later =>
        rw [if_neg later] at ok
        rw [eq_of_beq ok]
    next => contradiction

def limbColumn (rs : Wire) (col : Nat) : Bool :=
  match accumulate false col empty rs, accumulate true col empty rs with
  | some p, some n => compareColumn col p n
  | _, _ => false

theorem limbColumn_sound (rs : Wire) (col : Nat) (ok : limbColumn rs col = true) :
    if col = 0 then subtotal false rs col < subtotal true rs col
               else subtotal false rs col = subtotal true rs col := by
  unfold limbColumn at ok
  split at ok
  next p n hp hn =>
    obtain ⟨pv, ep⟩ := accumulate_correct _ _ _ _ _ empty_valid hp
    obtain ⟨nv, en⟩ := accumulate_correct _ _ _ _ _ empty_valid hn
    have result := compareColumn_sound _ _ _ pv nv ok
    have zeroVal : empty.total = 0 := rfl
    simpa only [ep, en, zeroVal, Nat.zero_add] using result
  next => contradiction

def limbCheck (rs : Wire) (count : Nat) : Bool :=
  limbColumn rs 0 && (List.range count).all fun j => limbColumn rs (j+1)

theorem limbCheck_implies_check (rs : Wire) (count : Nat) (ok : limbCheck rs count = true) :
    check rs count = true := by
  simp only [limbCheck, Bool.and_eq_true, List.all_eq_true] at ok
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨by simpa using limbColumn_sound rs 0 ok.1,
    by intro j hj; simpa using limbColumn_sound rs (j+1) (ok.2 j hj)⟩

theorem limbCheck_sound (rs : Wire) (xs : List Int) (accepted : limbCheck rs xs.length = true) :
    ¬ (∀ p ∈ decoded rs, 0 ≤ value p.2 xs) :=
  check_sound rs xs (limbCheck_implies_check _ _ accepted)

/-- Full reference path from transported coefficients and successful limb
operations to truth of a linear propositional source implication. -/
def limbCertifies (rows : List Row) (weights : List Nat) (n : Nat) :=
  weights.length == rows.length &&
    limbCheck (encode ((weights.zip rows).filter (fun p => p.1 != 0))) n

theorem limbCertifies_sound (rows : List Row) (weights : List Nat) (n : Nat)
    (ok : limbCertifies rows weights n = true) : certifies rows weights n = true := by
  obtain ⟨h, w⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨h, limbCheck_implies_check _ _ w⟩

theorem limb_implication_sound (premise claim : Formula) (n : Nat)
    (evidence : ∀ b ∈ (Formula.both premise (.neg claim)).branches true,
      ∃ w, limbCertifies b w n = true)
    (xs : List Int) (width : xs.length = n) (assumed : premise.truth xs = true) :
    claim.truth xs = true := by
  apply implication_sound premise claim n _ xs width assumed
  intro b hb
  obtain ⟨w, hw⟩ := evidence b hb
  exact ⟨w, limbCertifies_sound _ _ _ hw⟩

end NativeProof.Limbs
