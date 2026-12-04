import Std

/-! Arguments and destinations of Darwin ARM64 checked-fault calls.
The import model observes bytes passed to fwrite on stderr, then the exit
status. A successful return from fwrite may clobber every caller-saved register.
All addresses here are unslid. Darwin maps the image at a page-aligned slide. -/
namespace Norito.Native.Diagnostics

def bits (w lo n : Nat) := (w >>> lo) % 2^n

def relative (pc imm width scale : Nat) : Option Nat := do
  let offset : Int := if imm < 2^(width-1) then (imm : Int) else (imm : Int) - (2^width : Nat)
  let result := (pc : Int) + offset * (scale : Int)
  guard (0 ≤ result)
  return result.toNat

def page (pc w : Nat) := relative (pc / 4096 * 4096) (4 * bits w 5 19 + bits w 29 2) 21 4096

structure Render where
  stderrSlot : Nat
  bytes : Nat
  count : Nat
  writeTarget : Nat
  status : Nat
  exitTarget : Nat
  deriving DecidableEq, Repr

/-- Decode the ten words, including both call arguments and the unconditional
reload of W0 after the opaque returning call. fwrite's element size is one. -/
def decode (pc : Nat) (code : List Nat) : Option Render := do
  let [gp, slot, stream, cp, add, size, count, write, status, quit] := code | none
  guard (gp &&& 0x9f00001f == 0x90000008 && slot &&& 0xffc003ff == 0xf9400108 &&
    stream == 0xf9400103 && cp &&& 0x9f00001f == 0x90000000 &&
    add &&& 0xffc003ff == 0x91000000 && size == 0x52800021 &&
    count &&& 0xffe0001f == 0x52800002 && write &&& 0xfc000000 == 0x94000000 &&
    status &&& 0xffe0001f == 0x52800000 && quit &&& 0xfc000000 == 0x94000000)
  return ⟨(← page pc gp) + 8 * bits slot 10 12, (← page (pc+12) cp) + bits add 10 12,
    bits count 5 16, ← relative (pc+28) (bits write 0 26) 26 4, bits status 5 16,
    ← relative (pc+36) (bits quit 0 26) 26 4⟩

/-- Observable control classes over the complete set of external write/exit imports.
Other steps overapproximate local branches, internal calls, returns and pure libc calls. -/
inductive Op | ordinary | write | status | exit
  deriving DecidableEq

def classify (writes statuses exits : List Nat) (pc : Nat) : Op :=
  if pc ∈ writes then .write else if pc ∈ statuses then .status else
    if pc ∈ exits then .exit else .ordinary

inductive Outcome | returned | terminated
  deriving DecidableEq

/-- Finite executions record every call to fwrite on stderr. A returning fwrite
resumes at PC+4 regardless of its return value. Exit never returns. -/
inductive Trace (op : Nat → Op) : Nat → List Nat → Outcome → Prop
  | ret {pc} : op pc = .ordinary → Trace op pc [] .returned
  | stop {pc} : Trace op pc [] .terminated
  | step {pc next events result} : op pc = .ordinary → Trace op next events result → Trace op pc events result
  | status {pc events result} : op pc = .status → Trace op (pc+4) events result → Trace op pc events result
  | write {pc events result} : op pc = .write → Trace op (pc+4) events result → Trace op pc (pc::events) result

private theorem exitStops {op pc events result} (h : op pc = Op.exit)
    (t : Trace op pc events result) : events = [] ∧ result = .terminated := by
  cases t <;> simp_all

private theorem statusStops {op pc events result} (s : op pc = Op.status) (e : op (pc+4) = Op.exit)
    (t : Trace op pc events result) : events = [] ∧ result = .terminated := by
  cases t with
  | status _ next => exact exitStops e next
  | _ => simp_all

theorem terminalDiagnostic {op : Nat → Op}
    (paired : ∀ pc, op pc = .write → op (pc+4) = .status ∧ op (pc+8) = .exit)
    {pc events result} (t : Trace op pc events result) :
    events.length ≤ 1 ∧ (result = .returned → events = []) := by
  induction t with
  | ret _ | stop => simp
  | step _ _ ih | status _ _ ih => exact ih
  | write h next _ =>
    obtain ⟨s,e⟩ := paired _ h
    obtain ⟨rfl,rfl⟩ := statusStops s e next
    simp

theorem pairedFromTable (writes statuses exits : List Nat)
    (ok : writes.all (fun p => decide (classify writes statuses exits (p+4) = .status ∧
      classify writes statuses exits (p+8) = .exit)) = true) :
    ∀ pc, classify writes statuses exits pc = .write →
      classify writes statuses exits (pc+4) = .status ∧ classify writes statuses exits (pc+8) = .exit := by
  intro pc h
  have mem : pc ∈ writes := by
    by_cases m : pc ∈ writes
    · exact m
    · by_cases s : pc ∈ statuses <;> by_cases e : pc ∈ exits <;> simp [classify, m, s, e] at h
  exact of_decide_eq_true ((List.all_eq_true.mp ok) _ mem)

structure RotateGuard where
  limit : Nat
  high : Nat
  zero : Nat
  deriving DecidableEq, Repr

/-- Save FP/LR on the private stack, compare W1 to a width, branch unsigned
higher-or-same, then independently branch on W1 being zero. -/
def guards (pc : Nat) (code : List Nat) : Option RotateGuard := do
  let [save, fp, cmp, hs, cbz] := code | none
  guard (save == 0xa9bf7bfd && fp == 0x910003fd && cmp &&& 0xffc003ff == 0x7100003f &&
    hs &&& 0xff00001f == 0x54000002 && cbz &&& 0xff00001f == 0x34000001)
  return ⟨bits cmp 10 12, ← relative (pc+12) (bits hs 5 19) 19 4,
    ← relative (pc+16) (bits cbz 5 19) 19 4⟩

def selected (g : RotateGuard) (n : Nat) : Option Nat :=
  if g.limit ≤ n then some g.high else if n = 0 then some g.zero else none

/-- Source evaluation checks the right shift, then the subtraction, then the
wrapping left shift. Too-large shifts are faults even for a wrapping shift. -/
def source (width n first sub left : Nat) : Option Nat :=
  if width ≤ n then some first else if width < n then some sub else
    if width ≤ width - n then some left else none

theorem select_eq_source (width n first sub left : Nat) :
    selected ⟨width,first,left⟩ n = source width n first sub left := by
  by_cases high : width ≤ n
  · simp [selected, source, high]
  have safeSub : ¬width < n := by omega
  by_cases zero : n = 0
  · simp [selected, source, zero]
  have goodShift : ¬width ≤ width - n := by omega
  simp [selected, source, high, safeSub, zero, goodShift]

/-- Unsigned AArch64 conditional branch on the flags set by the checked preceding instruction. -/
inductive Test where | eq | hs | lo | hi | ls
  deriving DecidableEq, Repr

def test (t : Test) (left right : Nat) : Bool :=
  match t with
  | .eq => left == right
  | .hs => right ≤ left
  | .lo => left < right
  | .hi => right < left
  | .ls => left ≤ right

def bcond (pc w : Nat) : Option (Test × Nat) := do
  guard (w &&& 0xff000010 == 0x54000000)
  let t ← match bits w 0 4 with
    | 0 => some Test.eq | 2 => some .hs | 3 => some .lo | 8 => some .hi | 9 => some .ls | _ => none
  return (t, ← relative pc (bits w 5 19) 19 4)

/-- The literal digit helper checks its second ABI argument before any computation.
The taken route saves FP/LR then falls through directly into the diagnostic. -/
def digitGuard (pc : Nat) (code prologue : List Nat) : Option (Test × Nat × Nat) := do
  let [cmp, branch] := code | none
  guard (cmp &&& 0xffc003ff == 0xf100003f && prologue == [0xa9bf7bfd, 0x910003fd])
  let (t,dst) ← bcond (pc+4) branch
  return (t, bits cmp 10 12, dst + 8)

theorem digitCondition (index : Nat) :
    test .hs index 4 = decide (3 < index) := by simp [test]; omega

/-- The optimized checked CRC loop compares its end with the slice length loaded from X0+8. -/
def prefixGuard (pc : Nat) (code : List Nat) : Option (Test × Nat) := do
  let [save, fp, len, cmp, branch] := code | none
  guard ([save,fp,len,cmp] == [0xa9bf7bfd,0x910003fd,0xf9400408,0xeb08003f])
  bcond (pc+16) branch

theorem prefixCondition (stop len : Nat) :
    test .hi stop len = true ↔ ∃ i, i < stop ∧ (∀ j < i, j < len) ∧ ¬ i < len := by
  simp only [test,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨len,h,fun _ good => good,Nat.lt_irrefl _⟩
  · rintro ⟨i,hi,_,h⟩; omega

abbrev LengthGate := Test × Nat × Nat

/-- Follow the observed first conditional transfer from a sequence of unsigned length comparisons. -/
def lengthSelect (n : Nat) : List LengthGate → Option Nat
  | [] => none
  | (c,k,pc)::xs => if test c n k then some pc else lengthSelect n xs

def sourceBounds (i length : Nat) : List Nat → Option Nat
  | [] => none
  | pc::rest => if length ≤ i then some pc else sourceBounds (i+1) length rest

/-- Fixed header instructions copy the output descriptor to a private frame, load its
length into X21, and keep X21 intact through the first six guarded stores.
Successful stores use the lower output addresses already proved in bounds. -/
def headerGuards (pc : Nat) (code : List Nat) : Option (List LengthGate) := do
  guard (code.length == 30 && code.take 8 ==
    [0xd10103ff,0xa90157f6,0xa9024ff4,0xa9037bfd,0x9100c3fd,0x3dc00000,0x3d8003e0,0xf94007f5])
  let cb := code[8]!
  guard (cb &&& 0xff00001f == 0xb4000015)
  let firstTarget ← relative (pc+32) (bits cb 5 19) 19 4
  guard ((code.drop 9).take 4 == [0xa9402428,0xf94003f6,0x528009ca,0x390002ca] &&
    (code.drop 15).take 2 == [0x52800a4a,0x390006ca] &&
    (code.drop 19).take 2 == [0x52800a8a,0x39000aca] &&
    (code.drop 23).take 2 == [0x5280060a,0x39000eca] && code[27]! == 0x390012df)
  let rest ← [13,17,21,25,28].mapM fun off => do
    let cmp := code[off]!
    guard (cmp &&& 0xffc003ff == 0xf10002bf)
    let (c,dst) ← bcond (pc + 4*(off+1)) code[off+1]!
    return (c,bits cmp 10 12,dst)
  return (.eq,0,firstTarget)::rest

theorem headerSelection (n a b c d e f : Nat) :
    lengthSelect n [(.eq,0,a),(.eq,1,b),(.ls,2,c),(.eq,3,d),(.ls,4,e),(.eq,5,f)] =
    sourceBounds 0 n [a,b,c,d,e,f] := by
  by_cases h : n ≤ 5
  · have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> subst n <;> rfl
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : ¬ n ≤ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : ¬ n ≤ 4 := by omega
    have h5 : n ≠ 5 := by omega
    simp [lengthSelect,sourceBounds,test,h0,h1,h2,h3,h4,h5,h,show ¬ n ≤ 1 by omega,show ¬ n ≤ 3 by omega]

structure Chunk where
  underflow : Nat
  tail : Nat
  bytes : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Decode the slow checked UTF-8 chunk: X20=end, X19=cursor, X22=slice length.
SUBS/B.LO detects underflow, the second subtraction selects the tail, and the
eight comparisons validate each distinct source read in increasing byte order. -/
def chunkGuards (pc : Nat) (code : List Nat) : Option Chunk := do
  guard (code.length == 28 && code[0]! == 0xeb130298 && code[2]! == 0xd2800001 &&
    code[3]! == 0xf1002318 && code[5]! == 0xeb16027f)
  let (.lo, underflow) ← bcond (pc+4) code[1]! | none
  let (.lo, tail) ← bcond (pc+16) code[4]! | none
  let (.hs, first) ← bcond (pc+24) code[6]! | none
  let rest ← [7,10,13,16,19,22,25].mapM fun n => do
    let add := code[n]!
    guard (add &&& 0xffc003ff == 0x91000268 && code[n+1]! == 0xeb16011f)
    let (.hs, dst) ← bcond (pc+4*(n+2)) code[n+2]! | none
    return (bits add 10 12, dst)
  return ⟨underflow,tail,(0,first)::rest⟩

/-- The checked UTF dispatcher copies X2/X1 to X20/X19 and loads the slice length
in X22. It enters the slow chunk for end < start or end > length. -/
def slowDispatch (pc : Nat) (code : List Nat) : Option (Nat × Nat) := do
  guard (code.length == 13 && code.take 10 ==
    [0xd10283ff,0xa9065ff8,0xa90757f6,0xa9084ff4,0xa9097bfd,0x910243fd,
     0xaa0203f4,0xaa0103f3,0xa9405817,0xeb01005f] && code[11]! == 0xeb16029f)
  let (.lo, early) ← bcond (pc+40) code[10]! | none
  let (.hi, late) ← bcond (pc+48) code[12]! | none
  return (early,late)

def dispatch (targets : Nat × Nat) (start stop len : Nat) : Option Nat :=
  if test .lo stop start then some targets.1 else if test .hi stop len then some targets.2 else none

theorem dispatchSelection (q i stop len : Nat) :
    dispatch (q,q) i stop len = some q ↔ stop < i ∨ len < stop := by
  by_cases small : stop < i <;> by_cases large : len < stop <;> simp [dispatch,test,small,large]

/-- Establish the backward tail counter when the checked chunk dispatches to a short remainder. -/
theorem initialCounter (i stop : BitVec 64) (ordered : i.toNat ≤ stop.toNat) :
    (i.toNat+(stop.toNat-i.toNat)) % 2^64 = stop.toNat := by
  rw [show i.toNat+(stop.toNat-i.toNat) = stop.toNat by omega, Nat.mod_eq_of_lt stop.isLt]

theorem previousCounter (i remaining : Nat) (active : 0 < remaining) :
    ((i+remaining) % 2^64 + (2^64-1)) % 2^64 = (i+(remaining-1)) % 2^64 := by
  rw [Nat.mod_add_mod, show i+remaining+(2^64-1) = i+(remaining-1)+2^64 by omega, Nat.add_mod_right]

/-- Check the actual loop-carried decrement, load/accumulate and backward branch.
X19 and X22 are preserved, while X20 receives the computed predecessor X9. -/
def tailStep (pc : Nat) (code : List Nat) : Option Nat := do
  guard (code.length == 6 && code.take 5 == [0xd378dc0a,0x3874690b,0xaa0b0140,0xaa0903f4,0xeb09027f])
  let branch := code[5]!
  guard (branch &&& 0xff00001f == 0x54000001)
  relative (pc+20) (bits branch 5 19) 19 4

def machineBytes (i len : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (k,pc)::xs => if len ≤ (i+k) % 2^64 then some pc else machineBytes i len xs

def coreBytes (i len : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (k,pc)::xs => if len ≤ i+k then some pc else coreBytes i len xs

theorem bytesAgree (i len : Nat) (rows : List (Nat × Nat)) (space : i+8 < 2^64)
    (small : ∀ p ∈ rows, p.1 < 8) : machineBytes i len rows = coreBytes i len rows := by
  induction rows with
  | nil => rfl
  | cons pair rows ih =>
    rcases pair with ⟨k,pc⟩
    have h := small (k,pc) (List.mem_cons_self ..)
    change k < 8 at h
    have fits : i+k < 2^64 := by omega
    simp only [machineBytes, coreBytes, Nat.mod_eq_of_lt fits]
    rw [ih (fun p hp => small p (List.mem_cons_of_mem _ hp))]

def machineChunk (g : Chunk) (i stop len : Nat) : Option Nat :=
  if test .lo stop i then some g.underflow else if test .lo ((stop-i) % 2^64) 8 then none
  else machineBytes i len g.bytes

def coreChunk (g : Chunk) (i stop len : Nat) : Option Nat :=
  if stop < i then some g.underflow else if stop-i < 8 then none else coreBytes i len g.bytes

theorem chunkSelection (g : Chunk) (i stop len : BitVec 64) (small : ∀ p ∈ g.bytes, p.1 < 8) :
    machineChunk g i.toNat stop.toNat len.toNat = coreChunk g i.toNat stop.toNat len.toNat := by
  have bound := stop.isLt
  have fits : stop.toNat-i.toNat < 2^64 := by omega
  simp only [machineChunk,coreChunk,test,decide_eq_true_eq,Nat.mod_eq_of_lt fits]
  by_cases h : stop.toNat < i.toNat
  · simp [h]
  by_cases tail : stop.toNat - i.toNat < 8
  · simp [h,tail]
  simp only [h,tail,↓reduceIte]
  apply bytesAgree _ _ _ (by omega) small

/-- Tail lowering counts backward in X20, computing X9 = (X20-1) mod 2^64.
The source decrements its remaining count and then performs checked cursor+remaining. -/
def tailGuards (pc : Nat) (code : List Nat) : Option (Nat × Nat) := do
  let [sub,cmp,lo,cmpLen,hs] := code | none
  guard (sub == 0xd1000689 && cmp == 0xeb13013f && cmpLen == 0xeb16013f)
  let (.lo, overflow) ← bcond (pc+8) lo | none
  let (.hs, bounds) ← bcond (pc+16) hs | none
  return (overflow,bounds)

def tailMachine (faults : Nat × Nat) (i counter len : Nat) : Option Nat :=
  let address := (counter+(2^64-1)) % 2^64
  if test .lo address i then some faults.1 else if test .hs address len then some faults.2 else none

def tailCore (faults : Nat × Nat) (i remaining len : Nat) : Option Nat :=
  let address := i+(remaining-1)
  if 2^64 ≤ address then some faults.1 else if len ≤ address then some faults.2 else none

theorem tailSelection (bad : Nat × Nat) (i remaining len : BitVec 64) (active : 0 < remaining.toNat) :
    tailMachine bad i.toNat ((i.toNat+remaining.toNat) % 2^64) len.toNat =
    tailCore bad i.toNat remaining.toNat len.toNat := by
  have bi := i.isLt
  have br := remaining.isLt
  simp only [tailMachine,tailCore,test,decide_eq_true_eq]
  rw [Nat.mod_add_mod, show i.toNat + remaining.toNat + (2^64-1) = i.toNat+(remaining.toNat-1)+2^64 by omega,
      Nat.add_mod_right]
  by_cases over : 2^64 ≤ i.toNat + (remaining.toNat-1)
  · rw [Nat.mod_eq_sub_mod over, Nat.mod_eq_of_lt (by omega)]
    simp [over, show i.toNat+(remaining.toNat-1)-2^64 < i.toNat by omega]
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [over, show ¬ i.toNat+(remaining.toNat-1) < i.toNat by omega]

/-- The checked source operations handled by local carry, borrow, high-product and zero tests. -/
inductive Arithmetic where | add | sub | mul | dec
  deriving DecidableEq, Repr

structure ArithmeticGate where
  op : Arithmetic
  lhs : Nat
  rhs : Nat
  target : Nat
  deriving DecidableEq, Repr

def arithmeticGuard (pc prior branch : Nat) : Option ArithmeticGate := do
  let r := bits prior 5 5
  let m := bits prior 16 5
  let d := bits prior 0 5
  if branch &&& 0xff000000 == 0xb4000000 then
    return ⟨.dec, bits branch 0 5, 0, ← relative pc (bits branch 5 19) 19 4⟩
  if prior &&& 0xffe0fc00 == 0x9bc07c00 then
    guard (branch &&& 0xff00001f == 0xb5000000 + d && d != 31)
    return ⟨.mul, r, m, ← relative pc (bits branch 5 19) 19 4⟩
  let (c, target) ← bcond pc branch
  if prior &&& 0xffe0fc00 == 0xab000000 && c == .hs then return ⟨.add,r,m,target⟩
  if prior &&& 0xffe0fc00 == 0xeb000000 && c == .lo then return ⟨.sub,r,m,target⟩
  none

def arithTaken (op : Arithmetic) (a b : Nat) : Bool :=
  match op with
  | .add => (a+b) % 2^64 < a
  | .sub => a < b
  | .mul => a*b / 2^64 != 0
  | .dec => a == 0

def coreOverflow (op : Arithmetic) (a b : Nat) : Bool :=
  match op with
  | .add => 2^64 ≤ a+b
  | .sub => a < b
  | .mul => 2^64 ≤ a*b
  | .dec => a < 1

theorem arithmeticSelection (op : Arithmetic) (x y : BitVec 64) :
    arithTaken op x.toNat y.toNat = coreOverflow op x.toNat y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  cases op with
  | sub => rfl
  | dec => by_cases h : x.toNat = 0 <;> simp [arithTaken,coreOverflow,Nat.lt_one_iff,h]
  | mul =>
    by_cases h : x.toNat*y.toNat < 2^64
    · simp [arithTaken,coreOverflow,Nat.div_eq_of_lt h,Nat.not_le_of_lt h]
    · have pos := Nat.div_pos (Nat.le_of_not_gt h) (by decide : 0 < 2^64)
      simp [arithTaken,coreOverflow,Nat.ne_of_gt pos,Nat.le_of_not_gt h]
  | add =>
    by_cases big : 2^64 ≤ x.toNat+y.toNat
    · simp only [arithTaken,coreOverflow,Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt (by omega : x.toNat+y.toNat-2^64 < 2^64)]
      simp [big, show x.toNat+y.toNat-2^64 < x.toNat by omega]
    · simp [arithTaken,coreOverflow,big,Nat.mod_eq_of_lt (by omega : x.toNat+y.toNat < 2^64)]

def matchingArgs (op : Arithmetic) (a b x y : BitVec 64) : Prop :=
  if op = .dec then a = x else (a = x ∧ b = y) ∨ ((op = .add ∨ op = .mul) ∧ a = y ∧ b = x)

theorem localArithmetic (g : ArithmeticGate) (regs : Nat → BitVec 64) (x y : BitVec 64)
    (bind : matchingArgs g.op (regs g.lhs) (regs g.rhs) x y) :
    (if arithTaken g.op (regs g.lhs).toNat (regs g.rhs).toNat then some g.target else none) =
    (if coreOverflow g.op x.toNat y.toNat then some g.target else none) := by
  rw [arithmeticSelection]
  rcases g with ⟨op,l,r,pc⟩
  cases op <;> simp [matchingArgs] at bind
  all_goals first
    | rw [bind]
    | rcases bind with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [coreOverflow,h,k,Nat.add_comm,Nat.mul_comm]
    | obtain ⟨h,k⟩ := bind; simp [coreOverflow,h,k]
  all_goals rfl

/-- CMP Xn,Xm and B.HS or the reverse comparison B.LS encode failing slice bounds. -/
def indexGuard (pc prior branch : Nat) : Option (Nat × Nat × Nat) := do
  guard (prior &&& 0xffe0fc1f == 0xeb00001f)
  let r := bits prior 5 5
  let m := bits prior 16 5
  let (c,d) ← bcond pc branch
  match c with
  | .hs => return (r,m,d)
  | .ls => return (m,r,d)
  | _ => none

def writeWordCode : List Nat := [
  0xa9402408,0xeb01012a,0xfa482940,0x540004a2,0xeb010129,0x9a8933e9,0x540006a9,0x8b01010a,
  0x39000142,0xf100053f,0x54000620,0xd348fc4b,0x3900054b,0xf100093f,0x540005a0,0xd350fc4b,
  0x3900094b,0xf1000d3f,0x54000520,0xd358fc4b,0x39000d4b,0xf100113f,0x540004a0,0xd360fc4b,
  0x3900114b,0xf100153f,0x54000420,0xd368fc4b,0x3900154b,0xf100193f,0x540003a0,0xd370fc4b,
  0x3900194b,0xf1001d3f,0x54000320,0x8b010108,0xd378fc49,0x39001d09,0x52800000,0xd65f03c0,
  0x8b010109,0x39000122,0xd348fc4a,0x3900052a,0xd350fc4a,0x3900092a,0xd358fc4a,0x39000d2a,
  0xd360fc4a,0x3900112a,0xd368fc4a,0x3900152a,0xd370fc4a,0x3900192a,0x8b010108,0xd378fc49,
  0x39001d09,0x52800000,0xd65f03c0,0xa9bf7bfd,0x910003fd]
def readWordCode : List Nat := [
  0xa9402408,0xeb01012a,0xfa482940,0x54000262,0xeb01012a,0x9a8a33ea,0xd100054a,0xeb01013f,
  0xfa468940,0x54000329,0x8b010109,0x3940192a,0x3940152b,0x3940112c,0xb9400129,0xaa0c8129,
  0xaa0ba129,0xaa0ac129,0x8b010108,0x39401d08,0xaa08e120,0xd65f03c0,0x8b010109,0xb940012a,
  0x3940112b,0xaa0b814a,0x3940152b,0xaa0ba14a,0x39401929,0xaa09c149,0x8b010108,0x39401d08,
  0xaa08e120,0xd65f03c0,0xa9bf7bfd,0x910003fd]


/-- Match both routes from the slice descriptor load through the final return or the
private frame setup immediately preceding the source diagnostic. All branch
immediates in the two reviewed leaf routines are function-relative. -/
def frameWordGuard (write : Bool) (pc : Nat) (code : List Nat) : Option Nat := do
  let template := if write then writeWordCode else readWordCode
  guard (code == template)
  let reject ← bcond (pc+4*(if write then 6 else 9)) code[if write then 6 else 9]!
  guard (reject.1 == .ls && reject.2 + 8 == pc+4*code.length)
  return reject.2 + 8

/-- SUBS followed by CCMP #8/HS selects the fast word path. The slow writer
rejects zero available bytes or the first missing offset 1 through 7. The reader
rejects via CCMP #6/HI on the wrapped available-minus-one count. -/
def frameWordRefuses (write : Bool) (at_ len : Nat) : Bool :=
  if at_ ≤ len ∧ 8 ≤ len-at_ then false
  else if write then decide (len ≤ at_ ∨ len-at_ ∈ [1,2,3,4,5,6,7])
  else decide (¬ at_ < len ∨ ((len-at_+(2^64-1)) % 2^64) ≤ 6)

def firstWordBounds (at_ len : Nat) : Prop :=
  ∃ i, i < 8 ∧ (∀ j < i, at_+j < len) ∧ len ≤ at_+i ∧ at_+i < 2^64

theorem firstWord (at_ len : BitVec 64) : firstWordBounds at_.toNat len.toNat ↔ len.toNat < at_.toNat+8 := by
  have ba := at_.isLt
  have bl := len.isLt
  constructor
  · rintro ⟨i,h,_,bad,_⟩; omega
  · intro h
    by_cases short : len.toNat ≤ at_.toNat
    · refine ⟨0,by decide,?_,by omega,by omega⟩; intro j hj; omega
    · refine ⟨len.toNat-at_.toNat, by omega, ?_, by omega, by omega⟩
      intro j hj; omega

theorem wordSelection (write : Bool) (at_ len : BitVec 64) :
    frameWordRefuses write at_.toNat len.toNat = true ↔ firstWordBounds at_.toNat len.toNat := by
  rw [firstWord]
  have ba := at_.isLt
  have bl := len.isLt
  cases write
  · simp only [frameWordRefuses,Bool.false_eq_true,↓reduceIte]
    by_cases fast : at_.toNat ≤ len.toNat ∧ 8 ≤ len.toNat-at_.toNat
    · simp [fast]; omega
    simp only [fast,↓reduceIte,decide_eq_true_eq]
    by_cases short : len.toNat ≤ at_.toNat
    · simp [show ¬ at_.toNat < len.toNat by omega]; omega
    have eq : len.toNat-at_.toNat+(2^64-1) = (len.toNat-at_.toNat-1)+2^64 := by omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · simp [frameWordRefuses]; omega

inductive ImmediateGuard where | limit | carry | zeroSum
  deriving DecidableEq, Repr

def immediateGuard (pc prior branch : Nat) : Option (ImmediateGuard × Nat × Nat × Nat) := do
  let (c,dst) ← bcond pc branch
  let opcode := prior &&& 0xffc0001f
  let r := bits prior 5 5
  let k := bits prior 10 12
  if opcode == 0xf100001f && c == .ls then return (.limit,r,k,dst)
  if opcode == 0xb100001f && c == .hs then return (.carry,r,k,dst)
  if opcode == 0xb100001f && c == .eq then return (.zeroSum,r,k,dst)
  none

def immediateTaken (g : ImmediateGuard) (a k : Nat) : Bool :=
  match g with
  | .limit => a ≤ k
  | .carry => (a+k) % 2^64 < a
  | .zeroSum => (a+k) % 2^64 == 0

theorem immediateCarry (x k : BitVec 64) :
    immediateTaken .carry x.toNat k.toNat = decide (2^64 ≤ x.toNat + k.toNat) := arithmeticSelection .add x k

theorem unitCarry (x : BitVec 64) :
    immediateTaken .zeroSum x.toNat 1 = decide (2^64 ≤ x.toNat + 1) := by
  have bound := x.isLt
  by_cases h : x.toNat+1 = 2^64
  · simp [immediateTaken,h]
  have hlt : x.toNat+1 < 2^64 := by omega
  simp [immediateTaken,Nat.mod_eq_of_lt hlt,Nat.not_le_of_lt hlt]

def putLECode : List Nat := [
  0xa9bf7bfd,0x910003fd,0xa9402009,0xeb01010a,0xfa4a2042,0x54000189,0xb4000222,0xeb010108,
  0x9a8833e8,0x8b010129,0xb4000208,0x38001523,0xd348fc63,0xd1000508,0xf1000442,0x54ffff61,
  0x14000007,0xb40000c2,0x8b010128,0x38001503,0xd348fc63,0xf1000442,0x54ffffa1,0x52800000,
  0xa8c17bfd,0xd65f03c0]
def getLECode : List Nat := [
  0xa9bf7bfd,0x910003fd,0xb4000262,0xaa0003e8,0xd2800000,0xa9402109,0xcb0203ea,0x8b01004b,
  0xd100056b,0xeb01017f,0x540001c3,0xeb08017f,0x540002c2,0xd378dc0c,0x386b692d,0xaa0d0180,
  0xd100056b,0xb100054a,0x54fffee3,0xa8c17bfd,0xd65f03c0,0xd2800000,0xa8c17bfd,0xd65f03c0]

/-- X1 is the offset, X2 the count; X0 points to the two-word slice descriptor.
The slow writer decrements both remaining capacity and count; the fast loop
is entered only when CCMP established that the entire interval is writable. -/
def putLEGuard (pc : Nat) (code : List Nat) : Option Nat := do
  guard (code == putLECode)
  let zeroSpace := code[10]!
  guard (zeroSpace &&& 0xff00001f == 0xb4000008)
  relative (pc+40) (bits zeroSpace 5 19) 19 4

def putSlow : Nat → Nat → Bool
  | 0, _ => false
  | _+1, 0 => true
  | w+1, n+1 => putSlow w n

theorem putSlowRefuses (w n : Nat) : putSlow w n = true ↔ n < w := by
  induction w generalizing n with
  | zero => simp [putSlow]
  | succ w ih => cases n <;> simp [putSlow,ih]

def putLERefuses (at_ len width : Nat) : Bool :=
  if at_ ≤ len ∧ width ≤ len-at_ then false else putSlow width (len-at_)

theorem genericPutSelection (at_ len width : BitVec 64) :
    putLERefuses at_.toNat len.toNat width.toNat = true ↔
    ∃ i, i < width.toNat ∧ (∀ j < i, at_.toNat+j < len.toNat) ∧
      len.toNat ≤ at_.toNat+i ∧ at_.toNat+i < 2^64 := by
  have ba := at_.isLt
  have bl := len.isLt
  have normal : putLERefuses at_.toNat len.toNat width.toNat = true ↔ len.toNat-at_.toNat < width.toNat := by
    unfold putLERefuses
    split
    · simp; omega
    · exact putSlowRefuses _ _
  rw [normal]
  constructor
  · intro bad
    refine ⟨len.toNat-at_.toNat, bad, ?_, by omega, by omega⟩
    intro j hj; omega
  · rintro ⟨i,hi,_,bad,_⟩; omega

/-- The reader computes the top byte modulo 2^64, checks carry relative to X1
before checking the extent, and decrements the byte address until the negated
count wraps to zero. The zero-count branch returns before the descriptor load. -/
def getLEGuard (pc : Nat) (code : List Nat) : Option (Nat × Nat) := do
  guard (code == getLECode)
  let (.lo, overflow) ← bcond (pc+40) code[10]! | none
  let (.hs, bounds) ← bcond (pc+48) code[12]! | none
  return (overflow,bounds)

theorem remainingReadSafe (at_ width len : BitVec 64) (first : at_.toNat + (width.toNat-1) < len.toNat) :
    ∀ remaining, 0 < remaining → remaining ≤ width.toNat →
      at_.toNat+(remaining-1) < 2^64 ∧ at_.toNat+(remaining-1) < len.toNat := by
  have bound := len.isLt
  intro r hr hw; omega

/-- The loop's negated count increments with carry exactly on its last read. -/
theorem readCounter (remaining : BitVec 64) (active : 0 < remaining.toNat) :
    ((2^64-remaining.toNat)+1 < 2^64 ↔ 1 < remaining.toNat) ∧
    (2^64-remaining.toNat+1) % 2^64 = (2^64-(remaining.toNat-1)) % 2^64 := by
  have bound := remaining.isLt
  constructor
  · omega
  · congr 1; omega

end Norito.Native.Diagnostics
