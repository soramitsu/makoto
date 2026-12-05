import Std.Tactic
import Flow
import CrcSpan

namespace Norito.Release.Crc64Progress
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

abbrev Wd := BitVec 64
private abbrev W : Nat := 2^64

inductive Kind where
  | chunk (bytes : Nat) | one | upThree | downThree
  deriving DecidableEq, BEq, Repr, Inhabited

def advance (k : Kind) (x : Wd) : Wd :=
  match k with
  | .chunk b => x - BitVec.ofNat 64 b
  | .one => x-1
  | .upThree => x+3
  | .downThree => x-3

def repeatAfter (k : Kind) (x limit : Wd) : Bool :=
  match k with
  | .chunk b => decide (b ≤ x.toNat)
  | .one => decide (x ≠ 0)
  | _ => decide (x ≠ limit)

private def inverse : Wd := 0xaaaaaaaaaaaaaaab
private theorem inv3 : inverse*3 = 1 := by decide +kernel
private theorem threeInv : (3 : Wd)*inverse = 1 := by decide +kernel

private def distance (k : Kind) (x limit : Wd) : Wd :=
  match k with
  | .upThree => inverse*(limit-x)
  | .downThree => inverse*(x-limit)
  | _ => x

private theorem distanceNZ (x y : Wd) (h : x ≠ y) : inverse*(x-y) ≠ 0 := by
  intro zero
  have scaled := congrArg (fun (z : Wd) => 3*z) zero
  change 3*(inverse*(x-y)) = 3*0 at scaled
  rw [← BitVec.mul_assoc,threeInv] at scaled
  simp at scaled
  bv_omega

private theorem distance3 (k : Kind) (h : k = .upThree ∨ k = .downThree) (x lim : Wd) :
    distance k (advance k x) lim = distance k x lim - 1 := by
  rcases h with rfl | rfl
  · change inverse * (lim-(x+3)) = inverse*(lim-x) - 1
    rw [show lim-(x+3) = (lim-x)-3 by bv_omega,BitVec.mul_sub,inv3]
  · change inverse * ((x-3)-lim) = inverse*(x-lim) - 1
    rw [show (x-3)-lim = (x-lim)-3 by bv_omega,BitVec.mul_sub,inv3]

private def credit (k : Kind) (x lim : Wd) : Nat :=
  let d := (distance k x lim).toNat
  let floor := match k with | .chunk b => b | _ => 1
  if d < floor then W else d

private theorem minusDecreases (x : Wd) (b : Nat) (small : 0 < b ∧ b < W)
    (again : b ≤ (x-BitVec.ofNat 64 b).toNat) :
    (if (x-BitVec.ofNat 64 b).toNat < b then W else (x-BitVec.ofNat 64 b).toNat) <
    (if x.toNat < b then W else x.toNat) := by
  rw [if_neg (by omega)]
  by_cases q : x.toNat < b
  · rw [if_pos q]; exact BitVec.isLt _
  · rw [if_neg q,BitVec.toNat_sub_of_le]
    · simp [Nat.mod_eq_of_lt small.2]; omega
    · change (BitVec.ofNat 64 b).toNat ≤ x.toNat
      simp [Nat.mod_eq_of_lt small.2]; omega

private theorem decrement (k : Kind) (legal : ∀ b, k = .chunk b → 0 < b ∧ b < W) (x lim : Wd)
    (again : repeatAfter k (advance k x) lim = true) :
    credit k (advance k x) lim < credit k x lim := by
  cases k with
  | chunk b => exact minusDecreases x b (legal b rfl) (of_decide_eq_true again)
  | one =>
    apply minusDecreases x 1 (by decide)
    have nz : x-1 ≠ (0 : Wd) := of_decide_eq_true again
    bv_omega
  | upThree =>
    have ne : advance .upThree x ≠ lim := of_decide_eq_true again
    have nz := distanceNZ lim (advance .upThree x) (Ne.symm ne)
    change distance .upThree (advance .upThree x) lim ≠ 0 at nz
    unfold credit; rw [distance3 .upThree (.inl rfl)]
    apply minusDecreases _ 1 (by decide)
    rw [distance3 .upThree (.inl rfl)] at nz
    bv_omega
  | downThree =>
    have ne : advance .downThree x ≠ lim := of_decide_eq_true again
    have nz := distanceNZ (advance .downThree x) lim ne
    change distance .downThree (advance .downThree x) lim ≠ 0 at nz
    unfold credit; rw [distance3 .downThree (.inr rfl)]
    apply minusDecreases _ 1 (by decide)
    rw [distance3 .downThree (.inr rfl)] at nz
    bv_omega

def exits (k : Kind) (lim : Wd) : Nat → Wd → Bool
  | 0,_ => false
  | n+1,x =>
    let y := advance k x
    if repeatAfter k y lim then exits k lim n y else true

theorem loopReturns (k : Kind) (legal : ∀ b, k = .chunk b → 0 < b ∧ b < W) (x lim : Wd) :
    ∃ rounds, exits k lim rounds x = true := by
  by_cases again : repeatAfter k (advance k x) lim = true
  · obtain ⟨n,h⟩ := loopReturns k legal (advance k x) lim
    exact ⟨n+1,by simp [exits,again,h]⟩
  · exact ⟨1,by simp [exits,again]⟩
termination_by credit k x lim
decreasing_by exact decrement k legal x lim again

structure Loop where
  last : Nat
  update : Nat
  reg : Nat
  limit : Nat
  kind : Kind
  deriving Repr, Inhabited

-- Accept only straight-line instructions that preserve the two observed GPRs
-- and NZCV. SIMD registers are separate from GPRs. A post-index load/store
-- additionally overwrites its address register.
private def preserves (w x y : Nat) : Bool := Id.run do
  let rd := w%32
  let rn := w/32%32
  let safe (r : Nat) := r != x && r != y && r < 19
  let high := w &&& 0xffc00000
  let alu := w &&& 0xffe0fc00
  let post := w &&& 0xffe00c00
  if w &&& 0xbfe0fc00 = 0x0ee0e000 ∨ alu = 0x6e201c00 then return true
  if high ∈ [0xad000000,0xad400000,0x3dc00000,0x3d800000] then return true
  if post ∈ [0x3cc00400,0x3c800400,0x38000400] then return safe rn
  if post = 0x38400400 then return safe rn && safe rd && rn != rd
  if post = 0x38000000 ∨ high = 0x39000000 then return true
  if post = 0x38400000 ∨ high ∈ [0x39400000,0x91000000,0xd1000000] ∨
     (w &&& 0xff200000) ∈ [0x4a000000,0xca000000,0x8b000000] ∨
     alu = 0xf8607800 ∨ w &&& 0xff800000 = 0x92000000 then return safe rd
  return false

private def updateWord (l : Loop) : Nat :=
  (match l.kind with
  | .one => 0xf1000000+1024
  | .upThree => 0x91000000+3072
  | .downThree => 0xd1000000+3072
  | .chunk b => 0xd1000000+b*1024) + 33*l.reg

private def cmpWord (l : Loop) : Nat :=
  match l.kind with
  | .upThree | .downThree => 0xeb00001f+l.reg*2^16+l.limit*32
  | .chunk b => 0xf100001f+(b-1)*1024+l.reg*32
  | .one => 0

private def validKind : Kind → Bool
  | .chunk b => decide (b = 16 ∨ b = 128 ∨ b = 256)
  | _ => true

def loopShape (raw : Array Nat) (first : Nat) (l : Loop) : Bool :=
  validKind l.kind && l.reg < 19 && l.reg != l.limit &&
  (match l.kind with | .upThree | .downThree => l.limit < 19 | _ => l.limit == 31) &&
  first ≤ l.update && l.update < l.last && l.last < raw.size &&
  (if l.kind == .one then l.update+1 == l.last else l.update+1 < l.last) &&
  (List.range (l.last-first)).all (fun ix =>
    let pc := first+ix
    let w := raw[pc]!
    if pc == l.update then w == updateWord l
    else if pc+1 == l.last then w == cmpWord l
    else preserves w l.reg l.limit) &&
  (let b := raw[l.last]!
   let cc := match l.kind with | .chunk _ => 8 | _ => 1
   b &&& 0xff00001f == 0x54000000+cc &&
   Norito.Native.ReleaseCrc.branchTarget (4*l.last) b 5 19 == some (4*first))

inductive Op where
  | ret | go (t : Nat) | choose (a b : Nat) | counted (l : Loop)
  deriving Repr

structure Row where
  credit : Nat
  loop : Option Loop
  deriving Inhabited

def opcode (raw : Array Nat) (rows : Array Row) (pc : Nat) : Option Op := do
  let r ← rows[pc]?
  let w ← raw[pc]?
  if let some l := r.loop then
    guard (loopShape raw pc l)
    return .counted l
  if w == 0xd65f03c0 then return .ret
  if w &&& 0xfc000000 == 0x14000000 then
    let dest ← Norito.Native.ReleaseCrc.branchTarget (4*pc) w 0 26
    return .go (dest/4)
  if w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 ||
      w &&& 0x7e000000 == 0x36000000 then
    let width := if w &&& 0x7e000000 == 0x36000000 then 14 else 19
    let dest ← Norito.Native.ReleaseCrc.branchTarget (4*pc) w 5 width
    return .choose (pc+1) (dest/4)
  let _ ← Norito.Native.Flow.stackEffect w
  return .go (pc+1)

private def creditAt (rows : Array Row) (pc : Nat) := ((rows[pc]?).getD default).credit

private def localCheck (raw : Array Nat) (rows : Array Row) (pc : Nat) : Bool :=
  let v := creditAt rows pc
  let decreases (d : Nat) := 0 < creditAt rows d && creditAt rows d < v
  if v = 0 then true else match opcode raw rows pc with
    | some .ret => true
    | some (.go t) => decreases t
    | some (.choose a b) => decreases a && decreases b
    | some (.counted l) => validKind l.kind && decreases (l.last+1)
    | none => false

-- Each iteration above decodes last-first+1 individual instructions, and
-- has one conditional transfer at its final instruction. No interpreter
-- case permits an internal jump, exception handler, or call in that body.
inductive Returns (raw : Array Nat) (rows : Array Row) : Nat → Prop where
  | ret {p} : opcode raw rows p = some .ret → Returns raw rows p
  | go {p t} : opcode raw rows p = some (.go t) → Returns raw rows t → Returns raw rows p
  | choose {p a b} : opcode raw rows p = some (.choose a b) → Returns raw rows a →
        Returns raw rows b → Returns raw rows p
  | loop {p l} : opcode raw rows p = some (.counted l) →
        (∀ x limit : Wd, ∃ rounds, exits l.kind limit rounds x = true) →
        Returns raw rows (l.last+1) → Returns raw rows p

private theorem checkedReturns (raw : Array Nat) (rows : Array Row) (pc : Nat) (live : 0 < creditAt rows pc)
    (good : ∀ p, 0 < creditAt rows p → localCheck raw rows p = true) : Returns raw rows pc := by
  suffices all : ∀ depth p, creditAt rows p = depth → 0 < depth → Returns raw rows p by
    exact all _ pc rfl live
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro p eq pos
    have h := good p (by omega)
    simp only [localCheck,show ¬ creditAt rows p = 0 by omega,↓reduceIte] at h
    cases op : opcode raw rows p with
    | none => simp [op] at h
    | some mode =>
      cases mode with
      | ret => exact .ret op
      | go t =>
        simp [op] at h
        exact .go op (ih _ (by omega) t rfl h.1)
      | choose a b =>
        simp [op] at h
        exact .choose op (ih _ (by omega) a rfl h.1.1) (ih _ (by omega) b rfl h.2.1)
      | counted l =>
        simp [op] at h
        apply Returns.loop op _ (ih _ (by omega) (l.last+1) rfl h.2.1)
        apply loopReturns
        intro b e
        have legal := h.1
        simp [e,validKind] at legal
        rcases legal with rfl | rfl | rfl <;> decide

private theorem admitted {raw : Array Nat} {rows : Array Row}
    (cert : (List.range rows.size).all (localCheck raw rows) = true) (p : Nat)
    (live : 0 < creditAt rows p) : localCheck raw rows p = true := by
  apply List.all_eq_true.mp cert p
  apply List.mem_range.mpr
  by_cases inside : p < rows.size
  · exact inside
  · have missing : rows[p]? = none := by simp [inside]
    simp [creditAt,missing] at live
    exact False.elim (by exact Nat.not_lt_zero _ live)

-- B.NE observes Z and preserves all flags and registers. A taken B.NE to its own
-- address executes the same instruction for every subsequent finite step count.
private def followNE (raw : Array Nat) (left right start : Nat) : Nat → Option Nat
  | 0 => some start
  | k+1 => do
    let p ← followNE raw left right start k
    let word ← raw[p/4]?
    guard (word &&& 0xff00001f == 0x54000001)
    if left = right then return p+4
    Norito.Native.ReleaseCrc.branchTarget p word 5 19

private theorem staysAt (raw : Array Nat) (left right pc w : Nat)
    (nz : left ≠ right) (read : raw[pc/4]? = some w)
    (cond : w &&& 0xff00001f = 0x54000001)
    (back : Norito.Native.ReleaseCrc.branchTarget pc w 5 19 = some pc) (k : Nat) :
    followNE raw left right pc k = some pc := by
  induction k with
  | zero => rfl
  | succ k ih => simp [followNE,ih,read,cond,nz,back,guard]
