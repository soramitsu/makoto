import AddressContext

/-! Refine the translation context's symbolic origins to register bits.
The architecture supplies a fixed register snapshot and consistent answers
to security and execution-state queries during one announcement. A backing
store cell is observed only at its declared width. Stack and scratch storage
are separate from the architectural register file. -/
namespace NiuePay.AddressRegisters
open AddressContext AddressFlow AddressInstances EmulatorCallbacks EmulatorReadback
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

abbrev Word := BitVec 128

inductive Slot where
  | ns0 | s0 | ns1 | s1 | base01 | base11 | base02 | base12 | base03 | hyp | ctrl1 | ctrl2 | vbase | legacy | vctrl | scr64 | scr32 | hcr
  deriving DecidableEq

inductive Feed where
  | bank0 | bank1 | hyp | legacy
  deriving DecidableEq

structure Bank where
  plain : Slot
  secure : Slot
  deriving DecidableEq

structure Field where
  low : Nat
  width : Nat
  deriving DecidableEq

structure Load where
  base : Slot
  feed : Feed
  src : Field
  low : Nat
  high : Nat
  deriving DecidableEq

structure Program where
  bank0 : Bank
  bank1 : Bank
  load01 : Load
  load11 : Load
  load02 : Load
  vload : Load
  a11 : Field
  as1 : Field
  a12 : Field
  as2 : Field
  aid01 : Field
  cnp01 : Field
  aid11 : Field
  cnp11 : Field
  aid02 : Field
  cnp02 : Field
  aid12 : Field
  cnp12 : Field
  cnp03 : Field
  legacyId : Field
  fullId : Field
  vs : Field
  ns : Field
  eel2 : Field
  e2h : Field
  tge : Field
  rangeBit : Nat
  feature : Fin 259
  vmid16 : Fin 259
  sel2 : Fin 259
  vhe : Fin 259
  f0 : Fin 259
  f1 : Fin 259
  f2 : Fin 259
  f3 : Fin 259
  deriving DecidableEq

def standard : Program :=
  ⟨⟨.ns0,.s0⟩,⟨.ns1,.s1⟩,⟨.base01,.bank0,⟨0,64⟩,0,63⟩,
   ⟨.base11,.bank1,⟨0,64⟩,0,63⟩,⟨.base02,.hyp,⟨1,47⟩,1,47⟩,
   ⟨.vbase,.legacy,⟨0,64⟩,0,63⟩,
   ⟨22,1⟩,⟨36,1⟩,⟨22,1⟩,⟨36,1⟩,
   ⟨48,16⟩,⟨0,1⟩,⟨48,16⟩,⟨0,1⟩,⟨48,16⟩,⟨0,1⟩,⟨48,16⟩,⟨0,1⟩,⟨0,1⟩,
   ⟨48,8⟩,⟨48,16⟩,⟨19,1⟩,⟨0,1⟩,⟨18,1⟩,⟨34,1⟩,⟨27,1⟩,
   55,82,55,117,54,4,5,6,7⟩

structure Snapshot where
  bits : Slot → Word
  va : BitVec 64
  features : Fin 259 → Bool
  a32el2 : Bool

def sailCut (x : Word) (f : Field) := (x.extractLsb' f.low f.width).setWidth 128

def mask (w len : Nat) : BitVec w := (~~~(0#w)) >>> (w-len)

/-- The C shift-and-mask extraction. The wide variant is the value
contract of the arbitrary-width subrange primitive. -/
def generatedCut (w : Nat) (x : Word) (f : Field) :=
  (((x.setWidth w) >>> f.low) &&& mask w f.width).setWidth 128

def cut (c : Bool) (w : Nat) (x : Word) (f : Field) :=
  if c then generatedCut w x f else sailCut x f

theorem maskAt (n w i : Nat) (fits : n ≤ w) :
    (mask w n).getLsbD i = decide (i < n) := by
  simp [mask]
  omega

theorem cutExact (c : Bool) (w : Nat) (x : Word) (f : Field) (fits : f.low+f.width ≤ w) :
    cut c w x f = sailCut x f := by
  cases c
  · rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : f.width ≤ w := by omega
  by_cases live : i < f.width
  · have inWord : f.low+i < w := by omega
    simp [cut,sailCut,generatedCut,maskAt _ _ _ h,hi,live,inWord]
  · simp [cut,sailCut,generatedCut,maskAt _ _ _ h,hi,live]

def insert (x y : Word) (lo hi : Nat) :=
  let m := (mask 128 (hi-lo+1)) <<< lo
  (x &&& ~~~m) ||| ((y <<< lo) &&& m)

theorem inserted (x y : Word) (lo hi i : Nat) (order : lo ≤ hi) (fits : hi < 128) :
    (insert x y lo hi).getLsbD i =
      if lo ≤ i ∧ i ≤ hi then y.getLsbD (i-lo) else x.getLsbD i := by
  by_cases ok : i < 128
  · have size : hi-lo+1 ≤ 128 := by omega
    simp only [insert,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft,maskAt _ _ _ size]
    by_cases low : i < lo
    · have h : ¬ (lo ≤ i ∧ i ≤ hi) := by omega
      simp [ok,low,h]
    · by_cases high : i ≤ hi
      · have inside : i-lo < hi-lo+1 := by omega
        simp [ok,low,high,inside,Nat.le_of_not_lt low]
      · have outside : ¬ i-lo < hi-lo+1 := by omega
        simp [ok,low,high,outside]
  · have bad : ¬ i ≤ hi := by omega
    simp [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt ok),bad]


/-- `n - (m - 1ul)` is uint64 arithmetic. The inner subtraction wraps
when m is zero. -/
def span64 (m n : Nat) : Nat :=
  (BitVec.ofNat 64 n - (BitVec.ofNat 64 m - 1)).toNat

theorem spanExact (m n : Nat) (ord : m ≤ n) (fit : n < 128) :
    span64 m n = n-m+1 := by
  unfold span64
  simp [BitVec.toNat_sub,Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt (show m < 2^64 by omega)]
  omega

/-- Sequential update in the arbitrary-width runtime. One GMP
setbit/clearbit at a time, with a fresh destination copied from x. -/
def runtimeLoop (x y : Word) (m : Nat) : Nat → Word
  | 0 => x
  | k+1 =>
    let prior := runtimeLoop x y m k
    let bit := mask 128 1 <<< (k+m)
    if y.getLsbD k then prior ||| bit else prior &&& ~~~bit

theorem loopPrefix (x y : Word) (m k i : Nat) (live : i < 128) :
    (runtimeLoop x y m k).getLsbD i =
      if m ≤ i ∧ i < m+k then y.getLsbD (i-m) else x.getLsbD i := by
  induction k with
  | zero =>
    rw [if_neg (by omega),runtimeLoop]
  | succ k ih =>
    have selected : (mask 128 1 <<< (k+m)).getLsbD i = decide (i = k+m) := by
      simp only [BitVec.getLsbD_shiftLeft,maskAt 1 128 _ (by decide)]
      simp [live]
      apply Bool.eq_iff_iff.mpr; simp; omega
    by_cases top : i = k+m
    · rw [if_pos (by omega),show i-m=k by omega,runtimeLoop]
      split <;> simp_all
    · rw [runtimeLoop]
      have same : (m ≤ i ∧ i < m+(k+1)) ↔ (m ≤ i ∧ i < m+k) := by omega
      split <;> simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,selected,ih,same] <;> simp [live,top]

theorem updateExact (x y : Word) (m n : Nat) (ord : m ≤ n) (fit : n < 128) :
    runtimeLoop x y m (span64 m n) = insert x y m n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i live
  rw [spanExact m n ord fit,loopPrefix _ _ _ _ _ live,inserted _ _ _ _ _ ord fit]
  simp only [show (m ≤ i ∧ i < m+(n-m+1)) ↔ (m ≤ i ∧ i ≤ n) by omega]

/-- The normalization mask in the GMP runtime is 2^width-1.
The final mpz_get_ui exports the low 64 bits. -/
def subrange (x : Word) (m n : Nat) :=
  let normalized := (x >>> m) &&& (BitVec.allOnes (span64 m n)).setWidth 128
  (normalized.setWidth 64).setWidth 128

theorem subrangeExact (x : Word) (m n : Nat) (ord : m ≤ n)
    (fit : n < 128) (small : n-m < 64) :
    subrange x m n = cut true 128 x ⟨m,n-m+1⟩ := by
  rw [cutExact _ _ _ _ (by dsimp; omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i live
  simp only [subrange,spanExact m n ord fit,sailCut,BitVec.getLsbD_and,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes,BitVec.getLsbD_extractLsb']
  by_cases used : i < n-m+1
  · simp [used,live,show i < 64 by omega]
  · simp [used]

def toLarge (x : Word) (width : Nat) :=
  ((x.setWidth 64) &&& mask 64 width).setWidth 128

theorem toLargeExact (x : Word) (f : Field) (fit : f.low+f.width ≤ 64) :
    toLarge (cut true 64 x f) f.width = cut true 64 x f := by
  rw [cutExact _ _ _ _ fit]
  apply BitVec.eq_of_getLsbD_eq
  intro i live
  have ok : f.width ≤ 64 := by omega
  simp only [toLarge,sailCut,BitVec.getLsbD_and,BitVec.getLsbD_setWidth,maskAt _ _ _ ok,
    BitVec.getLsbD_extractLsb']
  by_cases used : i < f.width
  · simp [used,live,show i < 64 by omega]
  · simp [used]

/-- Only the update of bit zero in a fresh zero word is used.
This models the precise else-arm of update_fbits at that call site. -/
def rangeZero (va : BitVec 64) (n : Nat) : Bool :=
  let bit := (1#64) &&& (va >>> n)
  let tmp := if bit &&& 1#64 == 1#64 then (0#64 ||| (bit <<< 0)) else (0#64 &&& ~~~(bit <<< 0))
  tmp == 0#64

theorem rangeExact (va : BitVec 64) : rangeZero va 55 = !va.getLsbD 55 := by
  have t : (1#64 &&& (va >>> 55)) = (if va.getLsbD 55 then 1#64 else 0#64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i live
    cases test : va.getLsbD 55
    · cases i <;> simp; exact test
    · cases i <;> simp [test]
  simp only [rangeZero,t]
  cases va.getLsbD 55 <;> decide

def update (c : Bool) (x y : Word) (f : Field) (m n : Nat) : Word :=
  let slice := cut c 64 y f
  if c then runtimeLoop x (toLarge slice f.width) m (span64 m n)
  else insert x slice m n

theorem updateValue (c : Bool) (x y : Word) (f : Field) (m n : Nat)
    (src : f.low+f.width ≤ 64) (ord : m ≤ n) (dst : n < 128) :
    update c x y f m n = insert x (sailCut y f) m n := by
  cases c
  · rfl
  · simp only [update,↓reduceIte,toLargeExact _ _ src,updateExact _ _ _ _ ord dst]
    rw [cutExact _ _ _ _ src]

def extract (c : Bool) (x : Word) (f : Field) :=
  if c then subrange x f.low (f.low+f.width-1) else sailCut x f

theorem extractValue (c : Bool) (x : Word) (f : Field)
    (nonempty : 0 < f.width) (fits : f.low+f.width ≤ 128) (small : f.width ≤ 64) :
    extract c x f = cut c 128 x f := by
  cases c
  · rfl
  simp only [extract,↓reduceIte,subrangeExact _ f.low (f.low+f.width-1) (by omega) (by omega) (by omega)]
  simp [show f.low+f.width-1-f.low+1 = f.width by omega]

def sourceSlot (p : Program) (q : Config) : Feed → Slot
  | .bank0 => if q.a32 && q.secure then p.bank0.secure else p.bank0.plain
  | .bank1 => if q.a32 && q.secure then p.bank1.secure else p.bank1.plain
  | .hyp => .hyp
  | .legacy => .legacy

def load (c : Bool) (p : Program) (q : Config) (s : Snapshot) (l : Load) : Word :=
  update c (s.bits l.base) (s.bits (sourceSlot p q l.feed)) l.src l.low l.high

theorem banked (c : Bool) (q : Config) (s : Snapshot) (base : Slot) (feed : Feed) (i : Nat) :
    (load c standard q s ⟨base,feed,⟨0,64⟩,0,63⟩).getLsbD i =
      if i < 64 then (s.bits (sourceSlot standard q feed)).getLsbD i else (s.bits base).getLsbD i := by
  simp only [load]
  rw [updateValue _ _ _ _ _ _ (by decide) (by decide) (by decide),inserted _ _ _ _ _ (by decide) (by decide)]
  by_cases ok : i < 64
  · simp [sailCut,ok,show i ≤ 63 by omega,show i < 128 by omega]
  · simp [ok,show ¬ i ≤ 63 by omega]

theorem hyp (c : Bool) (q : Config) (s : Snapshot) (i : Nat) :
    (load c standard q s standard.load02).getLsbD i =
      if 1 ≤ i ∧ i ≤ 47 then (s.bits .hyp).getLsbD i else (s.bits .base02).getLsbD i := by
  simp only [load]
  rw [updateValue _ _ _ _ _ _ (by decide) (by decide) (by decide),inserted _ _ _ _ _ (by decide) (by decide)]
  change (if 1 ≤ i ∧ i ≤ 47 then (sailCut (s.bits .hyp) ⟨1,47⟩).getLsbD (i-1)
          else (s.bits .base02).getLsbD i) = _
  split
  · simp [sailCut,show i-1 < 47 by omega,show i-1 < 128 by omega,show 1+(i-1)=i by omega]
  · rfl

theorem bankField (c : Bool) (q : Config) (s : Snapshot) (base : Slot) (feed : Feed)
    (f : Field) (fits : f.low+f.width ≤ 64) :
    cut c 128 (load c standard q s ⟨base,feed,⟨0,64⟩,0,63⟩) f =
      sailCut (s.bits (sourceSlot standard q feed)) f := by
  rw [cutExact _ _ _ _ (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [sailCut,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',banked]
  by_cases live : i < f.width
  · rw [if_pos (show f.low+i < 64 by omega)]
  · simp [live]

theorem hypField (c : Bool) (q : Config) (s : Snapshot) (f : Field)
    (below : f.low+f.width ≤ 1 ∨ 48 ≤ f.low) (fits : f.low+f.width ≤ 128) :
    cut c 128 (load c standard q s standard.load02) f = sailCut (s.bits .base02) f := by
  rw [cutExact _ _ _ _ fits]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [sailCut,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',hyp]
  by_cases live : i < f.width
  · rw [if_neg (show ¬ (1 ≤ f.low+i ∧ f.low+i ≤ 47) by omega)]
  · simp [live]

/-- The supplied implementation fixes HaveEL at true for all levels.
This makes the secure-only fallback in IsSecureEL2Enabled and the
assertion failure in SCR_GEN_read unreachable on these paths. -/
def have64 (p : Program) (s : Snapshot) : Bool :=
  s.features p.f0 || s.features p.f1 || s.features p.f2 || s.features p.f3

def enable (c : Bool) (p : Program) (q : Config) (s : Snapshot) : Bool :=
  let scr := if have64 p s then s.bits .scr64 else cut c 64 (s.bits .scr32) ⟨0,32⟩
  (cut c 64 scr p.ns).getLsbD 0 ||
    (s.features p.sel2 && !q.a32 && (cut c 64 (s.bits .scr64) p.eel2).getLsbD 0)

def active (q : Config) (s : Snapshot) : Bool :=
  (s.bits (if have64 standard s then .scr64 else .scr32)).getLsbD 0 ||
    (s.features 117 && !q.a32 && (s.bits .scr64).getLsbD 18)

theorem atBit (c : Bool) (x : Word) (n : Nat) (fit : n < 64) :
    (cut c 64 x ⟨n,1⟩).getLsbD 0 = x.getLsbD n := by
  rw [cutExact _ _ _ _ (by dsimp; omega)]
  simp [sailCut]

theorem enableExact (c : Bool) (q : Config) (s : Snapshot) :
    enable c standard q s = active q s := by
  have ns (x : Word) : (cut c 64 x standard.ns).getLsbD 0 = x.getLsbD 0 :=
    atBit c x 0 (by decide)
  have eel2 (x : Word) : (cut c 64 x standard.eel2).getLsbD 0 = x.getLsbD 18 :=
    atBit c x 18 (by decide)
  cases test : have64 standard s <;> simp only [enable,active,test,ns,eel2,
    cutExact c 64 _ ⟨0,32⟩ (by decide)] <;> simp [sailCut,standard]

/-- ELIsInHost is called only at EL0 and EL2. EL0 tests both
E2H and TGE, even if E2H is clear. -/
def hosted (c : Bool) (p : Program) (q : Config) (s : Snapshot) : Bool :=
  let read (f : Field) := (cut c 64 (s.bits .hcr) f).getLsbD 0
  let bits := if q.level = 0 then
      ((read p.e2h).toNat * 2 + (read p.tge).toNat == 3)
    else read p.e2h
  if !s.features p.vhe || s.a32el2 then false else enable c p q s && bits

def hostOrigin (q : Config) (s : Snapshot) : Bool :=
  s.features 54 && !s.a32el2 && active q s && (s.bits .hcr).getLsbD 34 &&
    (decide (q.level ≠ 0) || (s.bits .hcr).getLsbD 27)

theorem hostExact (c : Bool) (q : Config) (s : Snapshot) :
    hosted c standard q s = hostOrigin q s := by
  have e (x : Word) : (cut c 64 x standard.e2h).getLsbD 0 = x.getLsbD 34 :=
    atBit c x 34 (by decide)
  have t (x : Word) : (cut c 64 x standard.tge).getLsbD 0 = x.getLsbD 27 :=
    atBit c x 27 (by decide)
  have join (a b : Bool) : (a.toNat * 2 + b.toNat == 3) = (a && b) := by
    cases a <;> cases b <;> rfl
  simp only [hosted,hostOrigin,e,t,join,enableExact,show standard.vhe = 54 from rfl]
  by_cases zero : q.level = 0 <;> cases s.features 54 <;> cases s.a32el2 <;>
    simp [zero,Bool.and_assoc]

def board (q : Config) (s : Snapshot) : Config := { q with host := hostOrigin q s }

/-- VMID_NONE and the alternate disabled result are both 16 zero bits.
HaveEL(EL2) in the pinned implementation is true. The read of the secure
EL2 feature still occurs on the disabled path. -/
def vmid (c : Bool) (p : Program) (q : Config) (s : Snapshot) : Word :=
  if enable c p q s then
    if !s.a32el2 then
      let id := extract c (load c p q s p.vload) p.fullId
      if s.features p.vmid16 && (cut c 64 (s.bits .vctrl) p.vs).getLsbD 0 then id
      else cut c 64 id ⟨0,8⟩
    else cut c 64 (s.bits .legacy) p.legacyId
  else if s.features p.sel2 then 0 else 0

def vmidOrigin (q : Config) (s : Snapshot) : Word :=
  if !active q s then 0
  else if !s.a32el2 && s.features 55 && (s.bits .vctrl).getLsbD 19 then
    sailCut (s.bits .legacy) ⟨48,16⟩
  else sailCut (s.bits .legacy) ⟨48,8⟩

theorem lowVmid (x : Word) :
    sailCut (sailCut x ⟨48,16⟩) ⟨0,8⟩ = sailCut x ⟨48,8⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i live
  by_cases used : i < 8
  · simp [sailCut,used,live,show i < 16 by omega]
  · simp [sailCut,used]

theorem vmidExact (c : Bool) (q : Config) (s : Snapshot) :
    vmid c standard q s = vmidOrigin q s := by
  have full : extract c (load c standard q s standard.vload) standard.fullId =
      sailCut (s.bits .legacy) ⟨48,16⟩ := by
    rw [extractValue _ _ _ (by decide) (by decide) (by decide)]
    exact bankField c q s .vbase .legacy ⟨48,16⟩ (by decide)
  have vs : (cut c 64 (s.bits .vctrl) standard.vs).getLsbD 0 =
      (s.bits .vctrl).getLsbD 19 := by
    rw [cutExact _ _ _ _ (by decide)]
    simp [standard,sailCut]
  simp only [vmid,vmidOrigin,enableExact,full,vs,cutExact c 64 _ ⟨0,8⟩ (by decide),
    cutExact c 64 _ standard.legacyId (by decide),lowVmid]
  cases active q s <;> cases s.a32el2 <;> simp [standard]

structure Values where
  vid : Word
  asid01 : Word
  asid11 : Word
  asid02 : Word
  asid12 : Word
  cnp01 : Word
  cnp11 : Word
  cnp02 : Word
  cnp12 : Word
  cnp03 : Word

/-- Evaluate the 128-bit overlays and the actual getters. -/
def values (c : Bool) (p : Program) (q : Config) (s : Snapshot) : Values :=
  let a := load c p q s p.load01
  let b := load c p q s p.load11
  let d := load c p q s p.load02
  ⟨vmid c p q s,extract c a p.aid01,extract c b p.aid11,extract c d p.aid02,
   extract c (s.bits .base12) p.aid12,extract c a p.cnp01,
   extract c b p.cnp11,extract c d p.cnp02,extract c (s.bits .base12) p.cnp12,
   cut c 64 (s.bits .base03) p.cnp03⟩

/-- The EL1 bank supplies the entire 16-bit ASID even though the
legacy register's own ASID field is only eight bits. The EL2 HTTBR
overlay contributes to neither of the two observed fields. -/
def origins (q : Config) (s : Snapshot) : Values :=
  let a := s.bits (if q.a32 && q.secure then .s0 else .ns0)
  let b := s.bits (if q.a32 && q.secure then .s1 else .ns1)
  ⟨vmidOrigin q s,sailCut a ⟨48,16⟩,sailCut b ⟨48,16⟩,sailCut (s.bits .base02) ⟨48,16⟩,
   sailCut (s.bits .base12) ⟨48,16⟩,sailCut a ⟨0,1⟩,sailCut b ⟨0,1⟩,
   sailCut (s.bits .base02) ⟨0,1⟩,sailCut (s.bits .base12) ⟨0,1⟩,sailCut (s.bits .base03) ⟨0,1⟩⟩

theorem fields (c : Bool) (q : Config) (s : Snapshot) :
    values c standard q s = origins q s := by
  simp only [values,vmidExact]
  simp only [standard]
  simp only [extractValue _ _ ⟨48,16⟩ (by decide) (by decide) (by decide),
    extractValue _ _ ⟨0,1⟩ (by decide) (by decide) (by decide)]
  erw [bankField c q s .base01 .bank0 ⟨48,16⟩ (by decide),
      bankField c q s .base11 .bank1 ⟨48,16⟩ (by decide),
      hypField c q s ⟨48,16⟩ (by decide) (by decide),
      cutExact c 128 (s.bits .base12) ⟨48,16⟩ (by decide),
      bankField c q s .base01 .bank0 ⟨0,1⟩ (by decide),
      bankField c q s .base11 .bank1 ⟨0,1⟩ (by decide),
      hypField c q s ⟨0,1⟩ (by decide) (by decide),
      cutExact c 128 (s.bits .base12) ⟨0,1⟩ (by decide),
      cutExact c 64 (s.bits .base03) ⟨0,1⟩ (by decide)]
  rfl

inductive Datum where
  | unknown
  | known (bits : Word)
  deriving DecidableEq

def resolve (v : Values) : Origin → Datum
  | .unknown => .unknown
  | .vmid => .known v.vid
  | .asid01 => .known v.asid01
  | .asid11 => .known v.asid11
  | .asid02 => .known v.asid02
  | .asid12 => .known v.asid12
  | .low01 => .known (insert v.asid01 0 8 15)
  | .low11 => .known (insert v.asid11 0 8 15)
  | .low02 => .known (insert v.asid02 0 8 15)
  | .low12 => .known (insert v.asid12 0 8 15)
  | .cnp01 => .known v.cnp01
  | .cnp11 => .known v.cnp11
  | .cnp02 => .known v.cnp02
  | .cnp12 => .known v.cnp12
  | .cnp03 => .known v.cnp03
  | .zero => .known 0

theorem narrow (x : Word) :
    insert (sailCut x ⟨48,16⟩) 0 8 15 = sailCut x ⟨48,8⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [inserted _ _ _ _ _ (by decide) (by decide)]
  simp only [sailCut,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb']
  by_cases low : i < 8
  · simp [low,show i < 16 by omega,Nat.not_le.mpr low]
  · by_cases high : i < 16
    · simp [low,show 8 ≤ i by omega,show i ≤ 15 by omega]
    · simp [high,low,show ¬ i ≤ 15 by omega]

def firstLevel (q : Config) :=
  (choose q.level q.a32 q.host q.secure).regime == .el10

def tcr (q : Config) : Slot := if firstLevel q then .ctrl1 else .ctrl2

/-- Selectors at unused sites are immaterial. The read list below
ensures that those selectors do not cause spurious register fetches. -/
def configure (c : Bool) (p : Program) (q : Config) (s : Snapshot) : Config :=
  let q := {q with host := hosted c p q s}
  let x := s.bits (tcr q)
  let test (field : Field) := (cut c 64 x field).getLsbD 0
  { q with
    higher := test (if firstLevel q then p.a11 else p.a12)
    wide := test (if firstLevel q then p.as1 else p.as2)
    common := s.features p.feature
    lower := if c then rangeZero s.va p.rangeBit else !s.va.getLsbD p.rangeBit }

def observed (q : Config) (s : Snapshot) : Config :=
  let q := board q s
  let x := s.bits (tcr q)
  { q with
    higher := x.getLsbD 22
    wide := x.getLsbD 36
    common := s.features 82
    lower := !s.va.getLsbD 55 }

theorem switches (c : Bool) (q : Config) (s : Snapshot) :
    configure c standard q s = observed q s := by
  simp only [configure,hostExact,observed,board]
  simp only [standard,rangeExact,ite_self,atBit c _ 22 (by decide),atBit c _ 36 (by decide)]

inductive Dependency where
  | a32 | security | a32el2
  deriving DecidableEq

inductive Action where
  | ask (d : Dependency)
  | fetch (r : Slot)
  | flag (i : Fin 259)
  deriving DecidableEq

def modeReads (p : Program) (s : Snapshot) : List Action :=
  [.flag p.f0] ++ if s.features p.f0 then [] else
  [.flag p.f1] ++ if s.features p.f1 then [] else
  [.flag p.f2] ++ if s.features p.f2 then [] else [.flag p.f3]

def enableReads (p : Program) (q : Config) (s : Snapshot) : List Action :=
  let scr := if have64 p s then Slot.scr64 else .scr32
  modeReads p s ++ [.fetch scr] ++
    if (s.bits scr).getLsbD 0 then [] else
    [.flag p.sel2] ++ if s.features p.sel2 then
      [.ask .a32] ++ (if q.a32 then [] else [.fetch .scr64])
    else []

def hostReads (p : Program) (q : Config) (s : Snapshot) (zero : Bool) : List Action :=
  [.flag p.vhe] ++ if s.features p.vhe then
    [.ask .a32el2] ++ if s.a32el2 then [] else enableReads p q s ++
      if active q s then [.fetch .hcr] ++ (if zero then [.fetch .hcr] else []) else []
  else []

theorem hostOrder (q : Config) (s : Snapshot) (zero : Bool) :
    hostReads standard q s zero =
      if !s.features 54 then [.flag 54] else if s.a32el2 then [.flag 54,.ask .a32el2] else
      [.flag 54,.ask .a32el2] ++ enableReads standard q s ++
        (if !active q s then [] else if zero then [.fetch .hcr,.fetch .hcr] else [.fetch .hcr]) := by
  simp only [hostReads,show standard.vhe = 54 from rfl]
  cases s.features 54 <;> cases s.a32el2 <;> cases active q s <;> cases zero <;> simp

/-- Both legacy bank readers evaluate ELUsingAArch32 first. The security
query is skipped on the false edge. Each TTBR0_EL2 read fetches HTTBR
even when the eventual getter cannot observe the overlaid bits. -/
def access (p : Program) (q : Config) (l : Load) : List Action :=
  let branch := match l.feed with
    | .hyp | .legacy => []
    | .bank0 | .bank1 => [Action.ask .a32] ++ if q.a32 then [.ask .security] else []
  [.fetch l.base] ++ branch ++ [.fetch (sourceSlot p q l.feed)]

/-- The 32-bit mode reads the legacy VTTBR directly. The 64-bit path
always builds the combined VTTBR_EL2 but only tests VS if VMID16 exists. -/
def vmidActions (p : Program) (q : Config) (s : Snapshot) : List Action :=
  enableReads p q s ++
  if active q s then
    [.ask .a32el2] ++
    if !s.a32el2 then
      [.flag p.vmid16] ++ (if s.features p.vmid16 then [.fetch .vctrl] else []) ++
      access p q p.vload
    else [.fetch .legacy]
  else [.flag p.sel2]

/-- A read of a freshly merged local is separate from a direct register
fetch. Dispatch and the address bit test need no architectural reads. -/
def actions (p : Program) (q : Config) (s : Snapshot) : Read → List Action
  | .security => [.ask .security]
  | .host0 => hostReads p q s true
  | .host2 => hostReads p q s false
  | .a32 => [.ask .a32]
  | .vmid => vmidActions p q s
  | .select | .full => [.fetch (tcr (board q s))]
  | .load01 => access p q p.load01
  | .load11 => access p q p.load11
  | .load02 => access p q p.load02
  | .read12 => [.fetch .base12]
  | .read03 => [.fetch .base03]
  | .feature => [.flag p.feature]
  | .via10 | .via20 | .via2 | .via3 | .rangeTest | .read01 | .read11 | .read02 => []

theorem order (q : Config) (s : Snapshot) :
    actions standard q s .load01 =
      [.fetch .base01,.ask .a32] ++ (if q.a32 then [.ask .security] else []) ++
        [.fetch (if q.a32 && q.secure then .s0 else .ns0)] ∧
    actions standard q s .load11 =
      [.fetch .base11,.ask .a32] ++ (if q.a32 then [.ask .security] else []) ++
        [.fetch (if q.a32 && q.secure then .s1 else .ns1)] ∧
    actions standard q s .load02 = [.fetch .base02,.fetch .hyp] ∧
    actions standard q s .feature = [.flag 82] := by
  cases h : q.a32 <;> simp [actions,standard,access,sourceSlot,h]

theorem vmidOrder (q : Config) (s : Snapshot) :
    actions standard q s .vmid =
      enableReads standard q s ++
      if !active q s then [.flag 117]
      else if s.a32el2 then [.ask .a32el2,.fetch .legacy]
      else [.ask .a32el2,.flag 55] ++
        (if s.features 55 then [.fetch .vctrl] else []) ++ [.fetch .vbase,.fetch .legacy] := by
  cases a : active q s <;> cases b : s.a32el2 <;>
    simp [actions,vmidActions,access,sourceSlot,standard,a,b]

structure Report where
  regime : Regime
  vmid : Datum
  asid : Datum
  cnp : Datum
  enter : List Action
  payload : List Action

def annotate (p : Program) (q : Config) (s : Snapshot) (v : Values) (obs : Selection × Payload) : Report :=
  let (sel,ctx) := obs
  ⟨sel.regime,resolve v ctx.vmid,resolve v ctx.asid,resolve v ctx.cnp,
   sel.reads.flatMap (actions p q s),ctx.reads.flatMap (actions p q s)⟩

def inspect (c : Bool) (p : Program) (t : Tables) (q : Config) (s : Snapshot) :=
  (describe t (configure c p q s)).map (annotate p q s (values c p q s))

def expected (q : Config) (s : Snapshot) :=
  annotate standard q s (origins q s) (description (observed q s))

variable {p u : Program} {t v : Tables}

theorem exactFields (prog : p = standard) (tables : Valid t) (c : Bool)
    (q : Config) (s : Snapshot) : inspect c p t q s = some (expected q s) := by
  subst p
  simp only [inspect,switches,fields,correct tables,Option.map_some,expected]

variable {α β : Type}

def handle (p : Program) (q : Config) (s : Snapshot) (step : α → Action → Option α) (x : α) (r : Read) :=
  (actions p q s r).foldlM step x

def effect (dep : α → Dependency → Option α) (x : α) : Action → Option α
  | .ask k => dep x k
  | .fetch _ | .flag _ => some x

def residual : Action → Option Dependency
  | .ask k => some k
  | .fetch _ | .flag _ => none

/-- Eliminate exactly the internal events. Calls that fail or change the
monitor state are kept, in order, with every repeated occurrence. -/
theorem reduce (dep : α → Dependency → Option α) (x : α) (es : List Action) :
    es.foldlM (effect dep) x = (es.filterMap residual).foldlM dep x := by
  induction es generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp [List.foldlM_cons,effect,residual,ih]

theorem sequence (q : Config) (s : Snapshot) (p : Program) (f : α → Action → Option α) (x : α) (rs : List Read) :
    rs.foldlM (handle p q s f) x = (rs.flatMap (actions p q s)).foldlM f x := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldlM_cons,handle,List.flatMap_cons,List.foldlM_append,ih]

/-- Internal fetches contribute no new architectural write.
The two composite EL1 loads may additionally call the AArch32 and security
dependencies. VMID and host mode may query execution state at EL2 and EL3.
No assumption is made about preservation of the monitor. -/
theorem frame (view : α → β) (dep : α → Dependency → Option α)
    (preserve : ∀ x d y, dep x d = some y → view y = view x)
    (q : Config) (s : Snapshot) (p : Program) (rs : List Read) (x y : α)
    (ran : rs.foldlM (handle p q s (effect dep)) x = some y) : view y = view x := by
  rw [sequence,reduce] at ran
  generalize (rs.flatMap (actions p q s)).filterMap residual = ds at ran
  induction ds generalizing x with
  | nil => cases ran; rfl
  | cons d ds ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨z,step,rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih z rest).trans (preserve x d z step)

def drive (c : Bool) (p : Program) (t : Tables) (q : Config) (s : Snapshot)
    (step : α → Action → Option α) (f : α → Event → Option α) (x : α) (a : Query) :=
  play (invoke pair c (expand t (configure c p q s) (handle p q s step) f)) x
    (if c then output else current) a

theorem trace (src : p = standard) (tgt : u = standard) (left : Valid t) (right : Valid v)
    (q : Config) (s : Snapshot) (step : α → Action → Option α)
    (f : α → Event → Option α) (x : α) (a : Query) :
    drive false p t q s step f x a = drive true u v q s step f x a := by
  subst p u
  simp only [drive,switches]
  exact (AddressContext.visible left right (observed q s) (handle standard q s step) f x a).2

theorem historic (tgt : u = standard) (valid : Valid v) (q : Config) (s : Snapshot)
    (dep : α → Dependency → Option α) (idle : ∀ x d, dep x d = some x)
    (f : α → Event → Option α) (x : α) (a : Query) :
    drive true u v q s (effect dep) f x a = play f x snapshot a := by
  subst u
  have same (x : α) (r : Read) : handle standard q s (effect dep) x r = some x := by
    unfold handle
    rw [reduce]
    generalize (actions standard q s r).filterMap residual = ds
    induction ds with
    | nil => rfl
    | cons d ds ih => simp [List.foldlM_cons,idle,ih]
  exact AddressContext.unchanged valid _ _ same f x a

#print axioms maskAt
#print axioms cutExact
#print axioms inserted
#print axioms spanExact
#print axioms loopPrefix
#print axioms updateExact
#print axioms subrangeExact
#print axioms toLargeExact
#print axioms rangeExact
#print axioms updateValue
#print axioms extractValue
#print axioms banked
#print axioms hyp
#print axioms bankField
#print axioms hypField
#print axioms atBit
#print axioms enableExact
#print axioms hostExact
#print axioms lowVmid
#print axioms vmidExact
#print axioms fields
#print axioms narrow
#print axioms switches
#print axioms order
#print axioms hostOrder
#print axioms vmidOrder
#print axioms exactFields
#print axioms reduce
#print axioms sequence
#print axioms frame
#print axioms trace
#print axioms historic
end NiuePay.AddressRegisters
