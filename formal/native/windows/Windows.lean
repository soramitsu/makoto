/- Executable semantics for the Windows release audit. Both decoders, memory,
   the import model and bounded execution reduce in the Lean kernel. -/
import Std

namespace Windows

inductive API where
  | getStdHandle | writeFile | exitProcess | readFile | getLastError
  | getProcessHeap | heapAlloc | heapFree
  deriving DecidableEq, Repr

-- Keep stack, relocated image, imports and the OS handle distinct. Unknown
-- values may be saved and restored, but cannot determine a branch or output.
inductive Val where
  | num (n : Nat)
  | image (va : Nat)
  | stack (offset : Nat)
  | api (name : API)
  | stdin | stdout | stderr | heap
  | block (id offset : Nat)
  | nonzero32
  | knownLow (bits value : Nat)
  | unknown
  deriving DecidableEq, Repr, Inhabited

inductive Op where
  | add | sub | mul | div | mod | shl | shr | band | bor | bxor | eq | lt
  deriving DecidableEq

inductive Expr where
  | lit (v : Val)
  | reg (i : Nat)
  | load (size : Nat) (addr : Expr)
  | low (bits : Nat) (a : Expr)
  | merge (bits : Nat) (old value : Expr)
  | choose (cond yes no : Expr)
  | bin (op : Op) (a b : Expr)

-- Reassemble the low four bytes from least to most significant. Both
-- BSWAP r32 and REV Wd, Wn clear the destination's upper 32 bits.
def Expr.reverse32 (a : Expr) : Expr :=
  let num := fun n => Expr.lit (.num n)
  let byte := fun d => Expr.bin .mod (.bin .div a (num d)) (num 256)
  let append := fun hi lo => Expr.bin .add (.bin .mul hi (num 256)) lo
  append (append (append (byte 1) (byte 256)) (byte 65536)) (byte 16777216)

inductive Effect where
  | set (i : Nat) (a : Expr)
  | store (size : Nat) (addr value : Expr)
  | jump (addr : Expr)
  | require (test : Expr)

structure Insn where
  next : Nat
  effects : List Effect

-- Each event authorizes one synchronous read, including a request at EOF.
-- Running out of events leaves execution open instead of inventing EOF.
inductive Input where
  | eof | byte (b : Nat) | error (code : Nat)
  deriving DecidableEq

inductive Write where
  | limit (n : Nat) | failure
  deriving DecidableEq

structure Scenario where
  input : List Input := []
  writes : List Write := []
  writeLimit : Nat := 4096
  failAfter : Option Nat := none
  allocationFails : Bool := false
  failAllocationAt : Option Nat := none -- zero-based HeapAlloc attempt

structure Image where
  arm : Bool
  entry : Nat
  base : Nat
  code : Nat → Option Insn
  sections : List (Nat × Nat × Nat)
  pointers : List (Nat × Val)
  scenario : Scenario := {}

-- Only ReadFile can inspect the event tape.
def Image.withoutInput (p : Image) : Image :=
  { p with scenario := { p.scenario with input := [] } }

def Image.sp (p : Image) := if p.arm then 31 else 4

def word : Nat := 2^64

def Val.low (bits : Nat) (a : Val) : Val :=
  match a with
  | .num n => .num (n % 2^bits)
  | .nonzero32 => if bits ≥ 32 then a else .unknown
  | .knownLow b n => if bits ≤ b then .num (n % 2^bits) else a
  | .stack n | .image n | .block _ n =>
    if bits ≥ 64 then a else if bits ≤ 4 then .num (n % 2^bits) else .unknown
  | _ => if bits ≥ 64 then a else .unknown

def Val.merge (bits : Nat) (old v : Val) : Val :=
  match v.low bits with
  | .num n => match old with
    | .num m => .num (m / 2^bits * 2^bits + n)
    | _ => .knownLow bits n
  | _ => .unknown

def Val.number : Val → Option Nat
  | .num n => some n
  | _ => none

def arith (op : Op) (x y : Nat) : Nat :=
  match op with
  | .add => x + y
  | .sub => (x + word - y % word) % word
  | .mul => x * y
  | .div => x / y
  | .mod => x % y
  | .shl => x <<< y
  | .shr => x >>> y
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y
  | .eq => if x = y then 1 else 0
  | .lt => if x < y then 1 else 0

def Val.binary (op : Op) (a b : Val) : Val :=
  match op, a, b with
  | _, .num x, .num y => .num (arith op x y)
  | .add, .stack x, .num y | .add, .num y, .stack x => .stack ((x+y) % word)
  | .add, .image x, .num y | .add, .num y, .image x => .image ((x+y) % word)
  | .add, .block i x, .num y | .add, .num y, .block i x => .block i ((x+y) % word)
  | .sub, .block i x, .num y => .block i (arith .sub x y)
  | .sub, .stack x, .num y => .stack (arith .sub x y)
  | .sub, .image x, .num y => .image (arith .sub x y)
  | .eq, .nonzero32, .num 0 | .eq, .num 0, .nonzero32 => .num 0
  | .eq, .image x, .num 0 | .eq, .num 0, .image x =>
    if 0x140000000 ≤ x && x < 0x140010000 then .num 0 else .unknown
  | .eq, .block _ 0, .num 0 | .eq, .num 0, .block _ 0 => .num 0
  | .eq, .stack x, .num 0 | .eq, .num 0, .stack x =>
    if x ≤ 4096 then .num 0 else .unknown
  | _, _, _ => .unknown

-- Compact representations keep reductions in kernel arithmetic. Fields are
-- little-endian. The surrounding checks establish widths and access bounds.
def readBits (n shift bits : Nat) := (n >>> shift) % (2^bits)

def putBits (old shift bits v : Nat) :=
  old ^^^ ((readBits old shift bits ^^^ (v % (2^bits))) <<< shift)

def Val.pack : Val → Nat
  | .unknown => 0
  | .num n => (n <<< 8) + 1
  | .image n => (n <<< 8) + 2
  | .stack n => (n <<< 8) + 3
  | .api .getStdHandle => 4
  | .api .writeFile => 5
  | .api .exitProcess => 6
  | .stdout => 7
  | .nonzero32 => 8
  | .api .readFile => 9
  | .api .getLastError => 10
  | .api .getProcessHeap => 11
  | .api .heapAlloc => 12
  | .api .heapFree => 13
  | .stdin => 14
  | .stderr => 15
  | .heap => 16
  | .block i n =>
    if i < word && n < word then (i <<< 72) + (n <<< 8) + 17 else 0
  | .knownLow b n => (n <<< 8) + 128 + b

def unpack (v : Nat) : Val :=
  let n := v >>> 8
  match v % 256 with
  | 1 => .num n
  | 2 => .image n
  | 3 => .stack n
  | 4 => .api .getStdHandle
  | 5 => .api .writeFile
  | 6 => .api .exitProcess
  | 7 => .stdout
  | 8 => .nonzero32
  | 9 => .api .readFile
  | 10 => .api .getLastError
  | 11 => .api .getProcessHeap
  | 12 => .api .heapAlloc
  | 13 => .api .heapFree
  | 14 => .stdin
  | 15 => .stderr
  | 16 => .heap
  | 17 => .block (n >>> 64) (n % word)
  | tag => if tag ≥ 128 then .knownLow (tag-128) n else .unknown

def getReg (regs i : Nat) := unpack (readBits regs (136*i) 136)
def setReg (regs i : Nat) (v : Val) := putBits regs (136*i) 136 v.pack

structure Storage where
  bytes : Nat := 0
  tags : Nat := 0
  -- An aligned heap pointer spill has a 64-bit offset in bytes and a
  -- separate allocation ID. Only a complete, intact tag can expose the ID.
  blockIds : Nat := 0
  deriving DecidableEq

-- Zero tags mean unknown, 1 means a numeric byte. A spilled pointer has
-- a distinct tag for each byte, including its position and kind.
def Storage.load (mem : Storage) (a size : Nat) : Val :=
  let tags := readBits mem.tags (8*a) (8*size)
  let n := readBits mem.bytes (8*a) (8*size)
  if tags = (2^(8*size) - 1) / 255 then .num n
  else if size = 8 && tags % 2^56 = 0x08070605040302 && tags >>> 56 ≥ 64 then
    match unpack (n*256 + ((tags >>> 56) - 64)) with
    | .block _ offset => .block (readBits mem.blockIds (8*a) 64) offset
    | v => v
  else .unknown

def Storage.put (mem : Storage) (a size : Nat) (v : Val) : Storage :=
  let spill := size == 8 && a % 8 == 0
  let tags := match v with
    | .num _ => (2^(8*size) - 1) / 255
    | .unknown | .nonzero32 | .knownLow .. => 0
    | _ => if spill && v.pack != 0 then ((64 + v.pack % 256) <<< 56) + 0x08070605040302 else 0
  let ids := match v with
    | .block i _ => if spill then putBits mem.blockIds (8*a) 64 i else mem.blockIds
    | _ => mem.blockIds
  ⟨putBits mem.bytes (8*a) (8*size) (v.pack >>> 8), putBits mem.tags (8*a) (8*size) tags, ids⟩

-- Partial and overlapping spills must never manufacture a tagged pointer.
#guard (List.range 8).all fun i =>
  let mem := Storage.put {} 0 8 (.stack 24)
  (mem.put i 1 (.num 0)).load 0 8 == .unknown &&
  (mem.put (i+1) 8 (.image 16)).load 0 8 == (if i = 7 then .stack 24 else .unknown)

def Storage.clear (mem : Storage) (a b : Nat) : Storage :=
  if a < b then {mem with tags := putBits mem.tags (8*a) (8*(b-a)) 0}
  else mem

structure State where
  pc : Val
  regs : Nat
  stack : Storage
  out : List Nat := []
  err : List Nat := []
  failed : List Nat := []
  consumed : Nat := 0
  writeCalls : Nat := 0
  lastError : Option Nat := none
  -- Attempt numbers are never reused, including after HeapFree or failure.
  allocationAttempts : Nat := 0
  allocations : List (Nat × Nat × Storage) := []
  deriving DecidableEq

def Image.limit (p : Image) : Nat := if p.arm then 4096 else 4088

def initial (p : Image) : State :=
  { pc := .image p.entry, regs := setReg 0 p.sp (.stack p.limit), stack := {} }

def State.sp (s : State) (p : Image) : Option Nat := do
  let .stack n := getReg s.regs p.sp | none
  guard (n ≤ p.limit)
  return n

def loadImage (p : Image) (addr size : Nat) : Option Val := do
  for (slot, v) in p.pointers do
    if slot < addr + size && addr < slot + 8 then
      guard (addr = slot ∧ size = 8)
      return v
  for (start, len, bytes) in p.sections do
    if start ≤ addr && addr + size ≤ start + len then
      return .num (readBits bytes (8*(addr-start)) (8*size))
  none

def load (p : Image) (s : State) (addr : Val) (size : Nat) : Option Val := do
  match addr with
  | .image a =>
    for slot in s.failed do
      if slot < a + size && a < slot + 4 then
        guard (slot = a ∧ size = 4)
        return .num 1
    loadImage p a size
  | .block i a =>
    let (n, mem) ← s.allocations.lookup i
    guard (a + size ≤ n)
    return mem.load a size
  | .stack a =>
    guard ((← s.sp p) ≤ a ∧ a + size ≤ p.limit)
    return s.stack.load a size
  | _ => none

def store (p : Image) (s : State) (addr : Val) (size : Nat) (v : Val) : Option State := do
  match addr with
  | .stack a =>
    guard (a + size ≤ p.limit)
    return { s with stack := s.stack.put a size v }
  | .block i a =>
    let (n, mem) ← s.allocations.lookup i
    guard (a + size ≤ n)
    let rest := s.allocations.filter (fun b => b.1 != i)
    return { s with allocations := (i, n, mem.put a size v) :: rest }
  | .image a =>
    -- The only supported global mutation is setting a MakotoStream error.
    let [_, (rw, len, _)] := p.sections | none
    guard (rw + 4 ≤ a ∧ a + 4 ≤ rw + len ∧ size = 4 ∧ v = .num 1)
    let .num selector ← loadImage p (a-4) 4 | none
    guard (0xfffffff4 ≤ selector ∧ selector ≤ 0xfffffff6)
    guard ((← loadImage p a 4) = .num 0)
    return { s with failed := a :: s.failed }
  | _ => none

def eval (p : Image) (s : State) : Expr → Option Val
  | .lit v => some v
  | .reg i => some (getReg s.regs i)
  | .load size a => do load p s (← eval p s a) size
  | .low bits a => do return (← eval p s a).low bits
  | .merge bits a b => do return (← eval p s a).merge bits (← eval p s b)
  | .bin op a b => do return Val.binary op (← eval p s a) (← eval p s b)
  | .choose c a b => do
    let n ← (← eval p s c).number
    if n ≠ 0 then eval p s a else eval p s b

-- All instruction operands are read in the pre-state, including the address
-- of a pair load with writeback and the old SP of a call.
def execute (p : Image) (s : State) (insn : Insn) : Option State := do
  let mut t := { s with pc := .image insn.next }
  let mut lowest := p.limit
  for effect in insn.effects do
    match effect with
    | .set i a =>
      let v ← eval p s a
      guard (i < 71 ∧ v.pack < 2^136)
      t := { t with regs := setReg t.regs i v }
    | .store size addr value =>
      let target ← eval p s addr
      if let .stack atSP := target then lowest := min lowest atSP
      t ← store p t target size (← eval p s value)
    | .jump a => t := { t with pc := ← eval p s a }
    | .require a => guard ((← (← eval p s a).number) ≠ 0)
  let old ← s.sp p
  let top ← t.sp p
  guard (min top old ≤ lowest)
  -- Invalidate released stack slots before any reuse.
  return { t with stack := t.stack.clear old top }

structure Observation where
  out : List Nat
  status : Nat
  err : List Nat := []
  live : List Nat := [] -- sizes still allocated when ExitProcess is called
  deriving DecidableEq, BEq, Repr

abbrev Result := Sum Observation State

-- Model only synchronous calls, preserving just the nonvolatile integer
-- registers. A nonzero BOOL result does not imply a particular numeric value.
def externalCall (p : Image) (s : State) (api : API) (event : Option Input) : Option Result := do
  let sp ← s.sp p
  guard (if p.arm then sp % 16 = 0 else sp % 16 = 8 ∧ sp + 40 ≤ p.limit)
  let arg := fun (i : Nat) => getReg s.regs (if p.arm then i else if i = 0 then 1 else if i = 1 then 2 else i+6)
  let mut t := { s with lastError := none }
  let mut result := Val.nonzero32
  match api with
  | .exitProcess =>
    return .inl ⟨s.out, ← ((arg 0).low 32).number, s.err, s.allocations.map (·.2.1)⟩
  | .getStdHandle =>
    match (arg 0).low 32 with
    | .num 0xfffffff5 => result := .stdout
    | .num 0xfffffff4 => result := .stderr
    | .num 0xfffffff6 => result := .stdin
    | _ => none
  | .getLastError => result := .knownLow 32 (← s.lastError)
  | .getProcessHeap => result := .heap
  | .heapAlloc =>
    guard (arg 0 = .heap ∧ (arg 1).low 32 = .num 8)
    let n ← (arg 2).number
    let i := s.allocationAttempts
    guard (0 < n ∧ n ≤ 4096 ∧ i < word)
    t := { t with allocationAttempts := i + 1 }
    if p.scenario.allocationFails || p.scenario.failAllocationAt == some i then result := .num 0
    else
      t := { t with allocations := (i, n, Storage.put {} 0 n (.num 0)) :: s.allocations }
      result := .block i 0
  | .heapFree =>
    guard (arg 0 = .heap ∧ (arg 1).low 32 = .num 0)
    let .block i 0 := arg 2 | none
    guard (s.allocations.lookup i).isSome
    t := { t with allocations := s.allocations.filter (fun b => b.1 != i) }
  | .readFile | .writeFile =>
    let n ← ((arg 2).low 32).number
    guard (0 < n ∧ n ≤ 4096)
    let overlapped ← if p.arm then some (arg 4) else load p s (.stack (sp+40)) 8
    guard (overlapped = .num 0)
    let .stack count := arg 3 | none
    let frameEnd := sp + (if p.arm then 0 else 48)
    guard (frameEnd ≤ count ∧ count % 4 = 0)
    if let .stack start := arg 1 then
      guard (frameEnd ≤ start ∧ start + n ≤ p.limit ∧ (start + n ≤ count ∨ count + 4 ≤ start))
    let mut progress := 0
    if api = .readFile then
      guard (arg 0 = .stdin ∧ n = 1)
      let .stack start := arg 1 | none
      t := { t with consumed := s.consumed + 1, stack := t.stack.clear start (start+1) }
      let input ← event
      match input with
      | .eof => pure ()
      | .error code =>
        guard (code < 2^32)
        t := { t with lastError := some code }
        result := .knownLow 32 0
      | .byte b =>
        guard (b < 256)
        t ← store p t (.stack start) 1 (.num b)
        progress := 1
    else
      guard (arg 0 = .stdout ∨ arg 0 = .stderr)
      -- Validate the whole buffer even when only a prefix will be accepted.
      let mut remaining := p.scenario.writeLimit
      -- A transient fault affects just this call. Later calls can progress.
      match p.scenario.writes[s.writeCalls]? with
      | some (.limit cap) => remaining := min remaining cap
      | some .failure =>
        remaining := 0
        result := .knownLow 32 0
      | none => pure ()
      t := { t with writeCalls := s.writeCalls + 1 }
      if let some budget := p.scenario.failAfter then
        let available := budget - (s.out.length + s.err.length)
        if available = 0 then result := .knownLow 32 0
        remaining := min remaining available
      progress := min n remaining
      let mut data := []
      for i in [:n] do
        let b ← (← load p s (Val.binary .add (arg 1) (.num i)) 1).number
        if i < progress then data := b :: data
      if arg 0 = .stdout then t := { t with out := s.out ++ data.reverse }
      else t := { t with err := s.err ++ data.reverse }
    t ← store p t (.stack count) 4 (.num progress)
  let ret ← if p.arm then some (getReg s.regs 30) else load p s (.stack sp) 8
  -- X19..X29 and SP, or RBX, RSP, RBP, RSI, RDI and R12..R15.
  let mask := if p.arm then (2^(136*30)-2^(136*19)) + (2^136-1) * 2^(136*31)
    else (2^136-1)*(2^(136*3)+2^(136*4)+2^(136*5)+2^(136*6)+2^(136*7)+
                          2^(136*12)+2^(136*13)+2^(136*14)+2^(136*15))
  let regs := setReg (t.regs &&& mask) 0 result
  let regs := if p.arm then regs else setReg regs 4 (.stack (sp+8))
  let frame := if api = .readFile ∨ api = .writeFile then 48 else 40
  let mem := if p.arm then t.stack else t.stack.clear sp (sp+frame)
  return .inr { t with pc := ret, regs, stack := mem }

def external (p : Image) (s : State) (api : API) : Option Result :=
  if api = .readFile then
    p.scenario.input[s.consumed]?.bind fun event =>
      externalCall p.withoutInput s api (some event)
  else externalCall p.withoutInput s api none

def step (p : Image) (s : State) : Option Result := do
  match s.pc with
  | .api name => external p s name
  | .image pc =>
    guard (p.base ≤ pc)
    let insn ← p.code pc
    return .inr (← execute p.withoutInput s insn)
  | _ => none

inductive Finishes (p : Image) : State → Observation → Prop where
  | exit : step p s = some (.inl o) → Finishes p s o
  | next : step p s = some (.inr t) → Finishes p t o → Finishes p s o

def run (p : Image) : Nat → State → Option Observation
  | 0, _ => none
  | fuel+1, s => match step p s with
    | some (.inl o) => some o
    | some (.inr t) => run p fuel t
    | none => none

theorem run_sound {p : Image} {s : State} {n : Nat} {o : Observation}
    (ok : run p n s = some o) : Finishes p s o := by
  induction n generalizing s with
  | zero => simp [run] at ok
  | succ n ih =>
    unfold run at ok
    split at ok
    · cases ok
      exact .exit (by assumption)
    · exact .next (by assumption) (ih ok)
    · contradiction

theorem unique {p : Image} {s : State} {a b : Observation}
    (first : Finishes p s a) (second : Finishes p s b) : a = b := by
  induction first with
  | exit h => cases second <;> simp_all
  | next h _ ih => cases second <;> simp_all

-- The source side is the observation of the verified Core for this input.
def Refines (p : Image) (core : Observation) : Prop :=
  Finishes p (initial p) core ∧ ∀ o, Finishes p (initial p) o → o = core

theorem of_run {p : Image} {core : Observation} {n : Nat}
    (ok : run p n (initial p) = some core) : Refines p core :=
  ⟨run_sound ok, fun _ h => unique h (run_sound ok)⟩

-- Report where execution stopped if a new toolchain needs another instruction.
def traceLength (p : Image) (s : State) : Nat → Except String Nat
  | 0 => .error "exhausted step bound"
  | fuel+1 => match step p s with
    | some (.inl _) => .ok 1
    | some (.inr t) => (traceLength p t fuel).map (· + 1)
    | none => .error s!"unsupported transition at {repr s.pc}"

end Windows
