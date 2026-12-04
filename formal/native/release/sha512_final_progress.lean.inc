open Norito.Native.Flow Norito.Release.Bounds

namespace Sha512FinalProgress

inductive Flag
  | tagHigh | widthEqual | widthDiffers | lastByte | oneBlock
  | groupsRemain | noTail | bytesRemain | guardDiffers
  deriving DecidableEq, Repr

inductive Op
  | go (i : Nat) | cond (f : Flag) (taken other : Nat)
  | align | copyLeft | subtract (amount : Nat) | advanceByte | compress
  | ret | failed
  deriving DecidableEq, Repr, Inhabited

-- The final tag uses MOV #32. The first three use the indexed data load.
def digestWidth (tag : Fin 4) : Nat := [48,64,28,32][tag.val]!

inductive Padding | early | late | last deriving DecidableEq, Repr

structure Case where
  tag : Fin 4
  accepted : Bool
  pad : Padding
  guardSame : Bool
  deriving Repr

def classify (tag : Fin 4) (cap consumed : BitVec 64) (stable : Bool) : Case :=
  let r := (consumed &&& 127).toNat
  ⟨tag, cap.toNat == digestWidth tag, if r = 127 then .last else if r < 112 then .early else .late, stable⟩

structure State where
  pc : Nat
  x8 : BitVec 64
  x10 : BitVec 64
  deriving Repr, DecidableEq

inductive Exit | ret | stackFailure deriving DecidableEq, Repr

inductive Transition
  | next (s : State) | compressor (s : State) | done (e : Exit)
  deriving DecidableEq, Repr

def branch (c : Case) (s : State) : Flag → Bool
  | .tagHigh => 2 < c.tag.val
  | .widthEqual => c.accepted
  | .widthDiffers => !c.accepted
  | .lastByte => c.pad == .last
  | .oneBlock => c.pad == .early
  | .groupsRemain => s.x10 != 0
  | .noTail => digestWidth c.tag == s.x8.toNat
  | .bytesRemain => digestWidth c.tag != s.x8.toNat
  | .guardDiffers => !c.guardSame

def step (op : Op) (c : Case) (s : State) : Transition :=
  let k := {s with pc := s.pc+1}
  match op with
  | .go n => .next {s with pc := n}
  | .cond f a b => .next {s with pc := if branch c s f then a else b}
  | .align => .next {k with x8 := BitVec.ofNat 64 (digestWidth c.tag) &&& 0xfffffffffffffff8}
  | .copyLeft => .next {k with x10 := s.x8}
  | .subtract n => .next {k with x10 := s.x10-BitVec.ofNat 64 n}
  | .advanceByte => .next {k with x8 := s.x8+1}
  | .compress => .compressor k
  | .ret => .done .ret
  | .failed => .done .stackFailure

-- Return includes the native RET or the terminal Darwin failure BL. A
-- compressor transition includes its BL and all 4,801 callee instructions.
structure Result where
  cost : Nat
  calls : Nat
  ending : Exit
  deriving DecidableEq, Repr

def walk (p : Array Op) (c : Case) : Nat → State → Option Result
  | 0, _ => none
  | gas+1, s => do
    let o ← p[s.pc]?
    match step o c s with
    | .done e => return ⟨1,0,e⟩
    | .next t =>
      let rest ← walk p c gas t
      return {rest with cost := rest.cost+1}
    | .compressor t =>
      let rest ← walk p c gas t
      return {rest with cost := rest.cost+4802, calls := rest.calls+1}

inductive Runs (p : Array Op) (c : Case) : State → Result → Prop where
  | terminal {s o e} (word : p[s.pc]? = some o) (native : step o c s = .done e) :
      Runs p c s ⟨1,0,e⟩
  | next {s o t r} (word : p[s.pc]? = some o) (native : step o c s = .next t) (cont : Runs p c t r) :
      Runs p c s {r with cost := r.cost+1}
  | compress {s o t r} (word : p[s.pc]? = some o) (native : step o c s = .compressor t)
      (callee : ∀ input oracle, Norito.Native.FixedRounds.returns CompressorSha512.machine oracle 4801 0 input = true)
      (cont : Runs p c t r) : Runs p c s {r with cost := r.cost+4802, calls := r.calls+1}

theorem walk_sound {p c gas s r} (done : walk p c gas s = some r) : Runs p c s r := by
  induction gas generalizing s r with
  | zero => contradiction
  | succ gas ih =>
    simp only [walk] at done
    cases word : p[s.pc]? with
    | none => simp [word] at done
    | some o =>
      simp only [word, bind, Option.bind] at done
      cases native : step o c s with
      | done e =>
        simp [native] at done
        subst r
        exact .terminal word native
      | next t =>
        cases tail : walk p c gas t with
        | none => simp [native,tail] at done
        | some v =>
          simp [native,tail] at done
          subst r
          exact .next word native (ih tail)
      | compressor t =>
        cases tail : walk p c gas t with
        | none => simp [native,tail] at done
        | some v =>
          simp [native,tail] at done
          subst r
          exact .compress word native CompressorSha512.allInputs (ih tail)

-- Every live register interval is checked against the linked instruction
-- destinations. An unrecognized class fails validation.
def keeps (w r : Nat) : Bool := Id.run do
  let d := bits w 0 5
  let g := bits w 25 4
  if w >>> 26 == 37 then return 19 ≤ r && r ≤ 29
  if w >>> 26 == 5 || w &&& 0xff000010 == 0x54000000 then return true
  -- Only vector-to-vector ALU and GPR-to-vector DUP occur in these groups.
  if [0x6f00e400,0x4f435400,0x4ee08400,0x6ee0b800,0x4e601c00,0x6ee04400,
      0x4e006000,0x4e080c00].any (fun op =>
        w == op || w &&& 0xfffffc00 == op || w &&& 0xffe0fc00 == op) then return true
  if w &&& 0xfffffc00 == 0x4d40cc00 then return true -- LD1R without writeback
  if [5,8,9,13].contains g then return d != r
  if w &&& 0x3a000000 == 0x28000000 then
    if bits w 23 2 != 2 then return false
    if bits w 26 1 == 1 || bits w 22 1 == 0 then return true
    return d != r && bits w 10 5 != r
  if w &&& 0x3b000000 == 0x39000000 ||
      (w &&& 0x3b200c00 == 0x38000000) || (w &&& 0x3b200c00 == 0x38200800) then
    return bits w 26 1 == 1 || bits w 22 1 == 0 || d != r
  return false

def preserved (raw : Array Nat) (from_ to_ reg : Nat) (changes : List Nat) : Bool :=
  (List.range (to_-from_+1)).all fun k =>
    let i := from_+k
    changes.contains i || (raw[i]?.map (fun w => keeps w reg)).getD false

def widthAddress (pc adrp add : Nat) : Option Nat := do
  guard (adrp &&& 0x9f00001f == 0x90000009 && add &&& 0xffc003ff == 0x91000129)
  let imm := bits adrp 5 19 * 4 + bits adrp 29 2
  let q := (pc / 4096 * 4096 : Nat)
  let located := (q : Int) + signed imm 21 * 4096 + (bits add 10 12 : Nat)
  guard (0 ≤ located)
  return located.toNat

def flagFor (offset branch compare : Nat) : Option Flag := do
  let code := branch % 16
  match offset, compare, code with
  | 0x38,0x7100091f,8 => return .tagHigh
  | 0x4c,0xeb08029f,0 => return .widthEqual
  | 0x60,0xeb08029f,1 => return .widthDiffers
  | 0xcc,0xf101feff,0 => return .lastByte
  | 0xe0,0xf101c2ff,3 => return .oneBlock
  | 0x248,_,1 => guard (compare &&& 0xffc003ff == 0xf100014a); return .groupsRemain
  | 0x250,0xeb08029f,0 => return .noTail
  | 0x284,0xeb08029f,1 => return .bytesRemain
  | 0x2a0,0xeb08013f,1 => return .guardDiffers
  | _,_,_ => none

def liftOne (env : Env) (base compressor : Nat) (raw : Array Nat) (i : Nat) : Option Op := do
  let w ← raw[i]?
  let pc := base+4*i
  let off := i*4
  match ← decode env false base (base+4*raw.size) pc w with
  | .ret => return .ret
  | .abort => return .failed
  | .call d resume => guard (d == compressor && resume == pc+4); return .compress
  | .choose other dest =>
    guard (other == pc+4 && base ≤ dest && (dest-base)%4 == 0)
    let prev ← raw[i-1]?
    let f ← flagFor off w prev
    return .cond f ((dest-base)/4) (i+1)
  | .go dest =>
    guard (base ≤ dest && (dest-base)%4 == 0)
    if off == 0x1bc then guard (w == 0x927df288); return .align
    if off == 0x1d8 then guard (w == 0xaa0803ea); return .copyLeft
    if off == 0x244 then guard (w &&& 0xffc003ff == 0xf100014a); return .subtract (bits w 10 12)
    if off == 0x278 then guard (w == 0x91000508); return .advanceByte
    return .go ((dest-base)/4)
