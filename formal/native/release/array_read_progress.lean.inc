import Lean

namespace Norito.Release.ArrayReadProgress

abbrev Byte := BitVec 8
abbrev Word := BitVec 64
def modulus := 2^64
inductive Layout | fixed | compact | dense deriving DecidableEq, Repr

def Layout.stride : Layout → Nat | .fixed => 9 | .compact => 2 | .dense => 1
structure Args where
  layout : Layout
  start : Word
  stop : Word
  length : Word
  count : Word
  byte : Nat → Byte

def finish (a : Args) := a.start.toNat + a.count.toNat * a.layout.stride

def subOne (n : Nat) := if n = 0 then modulus-1 else n-1

inductive CopyBranch | direct | self deriving DecidableEq, Repr
inductive State where
  | entry
  | beginHeader (pos : Nat)
  | headerByte (pos j : Nat) (acc : Word)
  | compareHeader (pos : Nat) (acc : Word)
  | beginCopy
  | checkCopy (offset remaining : Nat)
  | branchCopy (offset remaining : Nat)
  | copyByte (offset remaining address : Nat)
  deriving DecidableEq, Repr

-- Each arm represents consecutive machine instructions up to a branch,
-- including its destination RET on a terminal arm. The generator independently
-- checks all of these word-index traces against the linked ARM64 CFG.
inductive Move where
  | returned (cost : Nat) (value : Option Nat)
  | next (cost : Nat) (state : State)
  deriving DecidableEq, Repr

def headerAddress (pos j : Nat) := (pos + j + modulus - 2) % modulus

def step (mode : CopyBranch) (a : Args) : State → Move
  | .entry =>
    if a.stop.toNat < a.start.toNat then .returned 12 none
    else if a.length.toNat < a.stop.toNat then .returned 16 none
    else if (a.stop.toNat - a.start.toNat) / a.layout.stride < a.count.toNat then .returned 22 none
    else if a.layout = .dense then .next 24 .beginCopy
    else if a.start.toNat ≥ finish a then .next 26 .beginCopy
    else .next 31 (.beginHeader a.start.toNat)
  | .beginHeader pos => .next 3 (.headerByte pos a.layout.stride 0)
  | .headerByte pos j acc =>
    let offset := headerAddress pos j
    let direct := offset < a.length.toNat
    let address := if direct then offset else offset % max 1 a.length.toNat
    let acc' := (acc <<< 8) ||| (a.byte address).zeroExtend 64
    let j' := subOne j
    .next (if direct then 10 else 13) (if j' = 1 then .compareHeader pos acc' else .headerByte pos j' acc')
  | .compareHeader pos acc =>
    if acc ≠ 1 then .returned 5 none
    else let next := (pos + a.layout.stride) % modulus
         .next 5 (if next < finish a then .beginHeader next else .beginCopy)
  | .beginCopy =>
    if a.count.toNat = 0 then .returned 3 (some (finish a))
    else .next 5 (.checkCopy ((a.start.toNat+a.layout.stride-1)%modulus) a.count.toNat)
  | .checkCopy off rem => .next 2 (.branchCopy off rem)
  | .branchCopy off rem =>
    if off < a.length.toNat then
      .next 1 (if mode = .self then .branchCopy off rem else .copyByte off rem off)
    else .next 4 (.copyByte off rem (off % a.length.toNat))
  | .copyByte off rem _ =>
    -- LDRB/STRB leave all live control registers untouched. The post-indexed
    -- destination advances once per record. Return includes the final RET.
    if subOne rem = 0 then .returned 6 (some (finish a))
    else .next 5 (.checkCopy ((off+a.layout.stride)%modulus) (subOne rem))

inductive Runs (p : CopyBranch) (a : Args) : State → Nat → Option Nat → Prop where
  | ret {s n v} (arm : step p a s = .returned n v) : Runs p a s n v
  | more {s t k n v} (arm : step p a s = .next k t) (rest : Runs p a t n v) : Runs p a s (k+n) v

def Finishes (a : Args) (s : State) (cap : Nat) := ∃ n v, Runs .direct a s n v ∧ n ≤ cap

set_option linter.unusedSimpArgs false

private theorem ret {a s k v b} (h : step .direct a s = .returned k v) (le : k ≤ b) : Finishes a s b :=
  ⟨k,v,.ret h,le⟩
private theorem more {a s t k b c} (h : step .direct a s = .next k t)
    (f : Finishes a t b) (le : k+b ≤ c) : Finishes a s c := by
  obtain ⟨n,v,r,hb⟩ := f
  exact ⟨k+n,v,.more h r,by omega⟩

private theorem copy (a : Args) (off n : Nat) : Finishes a (.checkCopy off (n+1)) (11*(n+1)+1) := by
  induction n generalizing off with
  | zero =>
    apply more (b := 10) (by rfl)
    · by_cases h : off < a.length.toNat
      · apply more (b := 6) (by simp [step,h] <;> exact ⟨rfl, rfl⟩) (ret (by simp [step,subOne] <;> exact ⟨rfl, rfl⟩) (by decide)) (by decide)
      · apply more (b := 6) (by simp [step,h] <;> exact ⟨rfl, rfl⟩) (ret (by simp [step,subOne] <;> exact ⟨rfl, rfl⟩) (by decide)) (by decide)
    · decide
  | succ n ih =>
    apply more (b := 11*(n+1)+10) (by rfl)
    · have land (addr : Nat) : Finishes a (.copyByte off (n+1+1) addr) (11*(n+1)+6) :=
        more (by simp [step,subOne] <;> exact ⟨rfl, rfl⟩) (ih _) (by omega)
      by_cases h : off < a.length.toNat
      · exact more (by simp [step,h] <;> exact ⟨rfl, rfl⟩) (land _) (by omega)
      · exact more (by simp [step,h] <;> exact ⟨rfl, rfl⟩) (land _) (by omega)
    · omega

private theorem copyStart (a : Args) : Finishes a .beginCopy (11*a.count.toNat+6) := by
  cases eqn : a.count.toNat with
  | zero => exact ret (by simp [step,eqn] <;> exact ⟨rfl, rfl⟩) (by decide)
  | succ n => exact more (by simp [step,eqn] <;> exact ⟨rfl, rfl⟩) (copy a _ n) (by omega)

private theorem bytesToCompare (a : Args) (pos : Nat) (j : Nat) (acc : Word) (cap : Nat)
    (cont : ∀ w, Finishes a (.compareHeader pos w) cap) :
    Finishes a (.headerByte pos (j+2) acc) (13*(j+1)+cap) := by
  induction j generalizing acc with
  | zero =>
    apply more (b := cap)
    · simp [step,subOne] <;> exact ⟨rfl,rfl⟩
    · apply cont
    · split <;> omega
  | succ j ih =>
    apply more (b := 13*(j+1)+cap)
    · simp [step,subOne] <;> exact ⟨rfl,rfl⟩
    · apply ih
    · split <;> omega

-- Each remaining record has precisely stride-1 header bytes. The machine
-- outer branch compares the advanced register to X1 rather than testing n.
private theorem headers (a : Args) (n pos : Nat) (budget : Nat)
    (size : 2 ≤ a.layout.stride ∧ a.layout.stride ≤ 9) (fits : finish a < modulus)
    (exit : Finishes a .beginCopy budget)
    (inv : finish a = pos + (n+1)*a.layout.stride) :
    Finishes a (.beginHeader pos) (112*(n+1)+budget) := by
  induction n generalizing pos with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at inv
    have eq : (pos + a.layout.stride) % modulus = finish a := by rw [← inv, Nat.mod_eq_of_lt fits]
    have cont (w : Word) : Finishes a (.compareHeader pos w) (5+budget) := by
      by_cases h : w ≠ 1
      · exact ret (k := 5) (v := none) (by rw [step,if_pos h]) (by omega)
      · exact more (k := 5) (by simp only [step,if_neg h,eq,Nat.lt_irrefl,if_false]) exit (by omega)
    have k := bytesToCompare a pos (a.layout.stride-2) 0 _ cont
    have stride : a.layout.stride-2+2 = a.layout.stride := by omega
    rw [stride] at k
    exact more (by rfl) k (by omega)
  | succ n ih =>
    have next : finish a = (pos+a.layout.stride)+(n+1)*a.layout.stride := by
      rw [Nat.succ_mul] at inv; omega
    have pos' : pos+a.layout.stride < finish a := by
      have hp : 0 < (n+1)*a.layout.stride := Nat.mul_pos (by omega) (by omega)
      omega
    have repr : (pos+a.layout.stride)%modulus = pos+a.layout.stride := Nat.mod_eq_of_lt (by omega)
    have rest := ih (pos+a.layout.stride) next
    have cont (w : Word) : Finishes a (.compareHeader pos w) (5+112*(n+1)+budget) := by
      by_cases h : w ≠ 1
      · exact ret (k := 5) (v := none) (by rw [step,if_pos h]) (by omega)
      · exact more (k := 5) (by simp only [step,if_neg h,repr,if_pos pos']) rest (by omega)
    have k := bytesToCompare a pos (a.layout.stride-2) 0 _ cont
    have stride : a.layout.stride-2+2 = a.layout.stride := by omega
    rw [stride] at k
    exact more (by rfl) k (by omega)

def cap (a : Args) := 123*a.count.toNat+37

theorem entry (a : Args) : Finishes a .entry (cap a) := by
  have stridePos : 0 < a.layout.stride := by cases a.layout <;> decide
  by_cases reversed : a.stop.toNat < a.start.toNat
  · exact ret (by simp [step,reversed] <;> exact ⟨rfl, rfl⟩) (by unfold cap; omega)
  by_cases past : a.length.toNat < a.stop.toNat
  · exact ret (by simp [step,reversed,past] <;> exact ⟨rfl, rfl⟩) (by unfold cap; omega)
  by_cases short : (a.stop.toNat-a.start.toNat)/a.layout.stride < a.count.toNat
  · exact ret (by simp [step,reversed,past,short] <;> exact ⟨rfl, rfl⟩) (by unfold cap; omega)
  have fit : a.count.toNat*a.layout.stride ≤ a.stop.toNat-a.start.toNat :=
    (Nat.le_div_iff_mul_le stridePos).mp (by omega)
  have safe : finish a < modulus := by
    have bound := a.stop.isLt
    unfold finish modulus; omega
  have copyOK := copyStart a
  by_cases dense : a.layout = .dense
  · exact more (k := 24) (by simp only [step,if_neg reversed,if_neg past,if_neg short,if_pos dense]) copyOK (by unfold cap; omega)
  by_cases empty : finish a ≤ a.start.toNat
  · exact more (k := 26) (by simp only [step,if_neg reversed,if_neg past,if_neg short,if_neg dense,if_pos empty]) copyOK (by unfold cap; omega)
  have sizes : 2 ≤ a.layout.stride ∧ a.layout.stride ≤ 9 := by
    cases tag : a.layout <;> first | decide | simp_all
  obtain ⟨n, hn⟩ : ∃ n, a.count.toNat = n+1 := by
    cases h : a.count.toNat with
    | zero => simp [finish,h] at empty
    | succ n => exact ⟨n,rfl⟩
  have k := headers a n a.start.toNat _ sizes safe copyOK (by simp [finish,hn])
  apply more (k := 31) (by simp only [step,if_neg reversed,if_neg past,if_neg short,if_neg dense,if_neg empty]) k
  unfold cap; omega

end Norito.Release.ArrayReadProgress
