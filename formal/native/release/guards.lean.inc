namespace Norito.Release.Guards

open Norito.Native.Flow

abbrev W := BitVec 64
abbrev Memory := W → BitVec 8

def load64 (m : Memory) (a : W) : W :=
  m (a+7) ++ m (a+6) ++ m (a+5) ++ m (a+4) ++ m (a+3) ++ m (a+2) ++ m (a+1) ++ m a

def store64 (m : Memory) (a x : W) (p : W) : BitVec 8 :=
  let i := (p-a).toNat
  if i < 8 then x.extractLsb' (8*i) 8 else m p

theorem load_store_self (m : Memory) (a x : W) : load64 (store64 m a x) a = x := by
  have plusSub (i : W) : (a+i)-a = i := by rw [BitVec.add_sub_comm, BitVec.sub_self, BitVec.zero_add]
  have selfSub : a-a = 0 := BitVec.sub_self a
  simp only [load64, store64, plusSub, selfSub]
  change x.extractLsb' 56 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 32 8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8 = x
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

structure State where
  -- The instruction model admits only real GPRs in the forms below.
  reg : Nat → W
  mem : Memory
  z : Bool

def put (s : State) (d : Nat) (v : W) : State :=
  {s with reg := fun r => if r = d then v else s.reg r}

inductive Op where
  | adrp (d : Nat) (imagePage : W)
  | load (d base : Nat) (offset : W)
  | store (src base : Nat) (offset : W)
  | compare (lhs rhs : Nat)
  | bne (destination : Nat)
  | bl (destination : Nat)
  deriving DecidableEq

def decode (pc w : Nat) : Option Op := do
  let rt := bits w 0 5
  let rn := bits w 5 5
  if w &&& 0x9f000000 == 0x90000000 then
    guard (rt < 31)
    let imm := bits w 29 2 + 4 * bits w 5 19
    return .adrp rt (BitVec.ofInt 64 ((pc/4096*4096 : Nat) + 4096*signed imm 21))
  if w &&& 0xffc00000 == 0xf9400000 then
    guard (rt < 31 && rn < 31)
    return .load rt rn (BitVec.ofNat 64 (8 * bits w 10 12))
  if w &&& 0xffe00c00 == 0xf8400000 || w &&& 0xffe00c00 == 0xf8000000 then
    guard (rt < 31 && rn < 31)
    let off := BitVec.ofInt 64 (signed (bits w 12 9) 9)
    return (if bits w 22 1 == 1 then .load rt rn off else .store rt rn off)
  if w &&& 0xffe0fc1f == 0xeb00001f then
    let rm := bits w 16 5
    guard (rn < 31 && rm < 31)
    return .compare rn rm
  if w &&& 0xff00001f == 0x54000001 then return .bne (← target pc (bits w 5 19) 19)
  if w >>> 26 == 37 then return .bl (← target pc (bits w 0 26) 26)
  none

def decodeAll : Nat → List Nat → Option (List Op)
  | _, [] => some []
  | pc, w::ws => do return (← decode pc w) :: (← decodeAll (pc+4) ws)

-- PCs are image-relative. The Darwin loader supplies a page-aligned slide.
def step (slide : W) (pc : Nat) (s : State) : Op → Nat × State
  | .adrp d page => (pc+4, put s d (slide+page))
  | .load d n off => (pc+4, put s d (load64 s.mem (s.reg n + off)))
  | .store d n off => (pc+4, {s with mem := store64 s.mem (s.reg n + off) (s.reg d)})
  | .compare n m => (pc+4, {s with z := s.reg n == s.reg m})
  | .bne dst => (if s.z then pc+4 else dst, s)
  | .bl dst => (dst, put s 30 (slide+BitVec.ofNat 64 (pc+4)))

def execute (slide : W) : List Op → Nat → State → Nat × State
  | [], pc, s => (pc, s)
  | op::ops, pc, s =>
    let next := step slide pc s op
    execute slide ops next.1 next.2

def observes (slide : W) (pc : Nat) (ops : Option (List Op)) (s : State)
    (property : Nat → State → Prop) : Prop :=
  ∃ code, ops = some code ∧ property (execute slide code pc s).1 (execute slide code pc s).2

def guardValue (m : Memory) (slot : W) : W := load64 m (load64 m slot)

structure Site where
  setup : Nat
  frameDepth : Nat
  spillBelowFP : Nat
  save : Nat
  checkAt : Nat
  failure : Nat
  deriving DecidableEq

-- Conservatively admit only instruction classes that preserve X29. GPR data
-- operations have at most Rd as a GPR destination; the SIMD classes also
-- reject Rd = 29 so a vector-to-GPR move cannot escape this rule.
def preservesFP (w : Nat) : Bool :=
  let g := bits w 25 4
  let rt := bits w 0 5
  let rn := bits w 5 5
  let fpOrSimd := bits w 26 1 == 1
  if [5,7,8,9,13,15].contains g then rt != 29
  else if g == 10 || g == 11 then
    w == 0xd65f03c0 || w == 0xd63f0200 || w &&& 0x7c000000 == 0x14000000 ||
    w &&& 0xff000010 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 ||
    w &&& 0x7e000000 == 0x36000000
  else if w &&& 0x3a000000 == 0x28000000 then
    (bits w 22 1 == 0 || fpOrSimd || (rt != 29 && bits w 10 5 != 29)) &&
    (rn != 29 || bits w 23 1 == 0)
  else if w &&& 0x3b000000 == 0x39000000 || w &&& 0x3b000000 == 0x38000000 then
    (fpOrSimd || bits w 22 2 == 0 || rt != 29) &&
    (rn != 29 || w &&& 0x3b000000 == 0x39000000 || bits w 10 1 == 0)
  else if w &&& 0x3b000000 == 0x18000000 then fpOrSimd || rt != 29
  else if w &&& 0xbe000000 == 0x0c000000 then rn != 29 || bits w 23 1 == 0
  else false

-- Offset and size of a direct FP/SP-relative store. Indexed stores outside
-- the supported classes require a different proof; they fail closed.
inductive StackAccess
  | noDirectStore
  | store (relative : Int) (size : Nat)
  | unsupported
  deriving DecidableEq

def stackAccess (w : Nat) : StackAccess := Id.run do
  let rn := bits w 5 5
  if !([4,6,12,14].contains (bits w 25 4) && (rn == 29 || rn == 31)) then
    return .noDirectStore
  let simd := bits w 26 1 == 1
  if w &&& 0x3a000000 == 0x28000000 then
    if bits w 22 1 == 1 then return .noDirectStore
    if bits w 23 2 != 2 then return .unsupported
    let width : Nat := 4 * 2^(if simd then bits w 30 2 else bits w 31 1)
    return .store (signed (bits w 15 7) 7 * width) (2*width)
  let op := w &&& 0x3b000000
  if op == 0x18000000 then return .noDirectStore
  if op != 0x39000000 && op != 0x38000000 then return .unsupported
  let opc := bits w 22 2
  if (if simd then opc % 2 == 1 else opc != 0) then return .noDirectStore
  let width : Nat := if simd && opc == 2 then 16 else 2^(bits w 30 2)
  if op == 0x39000000 then return .store (width * bits w 10 12 : Nat) width
  if bits w 21 1 != 0 || bits w 10 2 != 0 then return .unsupported
  return .store (signed (bits w 12 9) 9) width

def clearSpill (s : Site) (w depth : Nat) : Bool :=
  match stackAccess w with
  | .unsupported => false
  | .noDirectStore => true
  | .store off n =>
    let base := if bits w 5 5 == 29 then s.frameDepth else depth
    let first := off - (base : Int)
    let spill := -((s.frameDepth + s.spillBelowFP : Nat) : Int)
    first + n ≤ spill || spill + 8 ≤ first

-- Check every normal outgoing edge in Flow.eval against the permitted predecessors.
-- Calls may target only routine entries/import stubs. The two Darwin stack probes
-- can each return to the next prologue word.
def edges (env : Env) (depthAt : Nat → Nat) (lo hi pc w depth : Nat) (site : Option Site) : Bool := Id.run do
  if depth != depthAt pc || depth % 16 != 0 || depthAt lo != 0 then return false
  let some es := eval env lo hi w ⟨pc, depth⟩ | return false
  let valid := es.all fun event => match event with
    | .localStep n => lo ≤ n.pc && n.pc < hi && n.depth == depthAt n.pc
    | .tailCall dst d => env.entries.contains dst && d == 0
    | _ => true
  if !valid then return false
  let stop := es.contains .stop
  let some s := site | return !stop
  if !(lo ≤ s.save && s.save+16 ≤ s.checkAt && s.checkAt+24 ≤ s.failure && s.failure < hi) then
    return false
  if stop != (pc == s.failure) then return false
  if !(lo ≤ s.setup && s.setup+4 ≤ s.save && 8 ≤ s.spillBelowFP) then return false
  if pc == s.setup && !(w &&& 0xffc003ff == 0x910003fd &&
      depth == s.frameDepth + bits w 10 12) then return false
  if s.setup < pc && pc ≤ s.checkAt+20 && !preservesFP w then return false
  if s.save+16 ≤ pc && pc ≤ s.checkAt+20 &&
      (depth < s.frameDepth+s.spillBelowFP || !clearSpill s w depth) then return false
  let ordinary := (bits w 25 4 != 10 && bits w 25 4 != 11) || (w == 0xd63f0200 && env.probes.contains pc)
  if pc < s.save+16 && (!ordinary || es.length != 1) then return false
  return es.all fun event => match event with
    | .localStep n =>
      lo ≤ n.pc && n.pc < hi &&
      (n.pc != s.failure || pc == s.checkAt+20) &&
      (pc ≤ s.checkAt+20 || s.checkAt+20 < n.pc) &&
      (!(s.checkAt < n.pc && n.pc ≤ s.checkAt+20) || (ordinary && n.pc == pc+4)) &&
      (!(lo < n.pc && n.pc < s.save+16) || (ordinary && n.pc == pc+4)) &&
      (s.save+16 ≤ pc || n.pc == pc+4)
    | .tailCall dst d => env.entries.contains dst && d == 0
    | _ => true

def block (env : Env) (depthAt : Nat → Nat) (lo hi pc : Nat) (site : Option Site) : List (Nat × Nat) → Bool
  | [] => true
  | (w,d)::ws => edges env depthAt lo hi pc w d site && block env depthAt lo hi (pc+4) site ws

def directStores (pc : Nat) (s : Site) : List (Nat × Nat) → Nat
  | [] => 0
  | (w,_)::ws =>
    let count := match stackAccess w with
      | .store _ _ => if s.save+16 ≤ pc && pc ≤ s.checkAt+20 then 1 else 0
      | _ => 0
    count + directStores (pc+4) s ws

end Norito.Release.Guards
