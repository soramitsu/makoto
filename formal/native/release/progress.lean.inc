namespace Norito.Release.Progress

inductive Op where
  | ret
  | mov (d s : Nat)
  | movz (d imm : Nat)
  | cmp (s imm : Nat)
  | add (d s imm : Nat)
  | lsr (d s bits : Nat)
  | blo (target : Nat)
  | cbz32 (r target : Nat)
  | cbnz64 (r target : Nat)
  deriving DecidableEq, Repr

def target19 (pc w : Nat) : Option Nat :=
  let d := (w >>> 5) % 2^19
  if d < 2^18 then some (pc+d)
  else if 2^19-d ≤ pc then some (pc-(2^19-d)) else none

def decode (pc w : Nat) : Option Op :=
  let d := w % 32
  let s := (w >>> 5) % 32
  let m := (w >>> 16) % 32
  if w == 0xd65f03c0 then some .ret
  else if w &&& 0xffe0ffe0 == 0xaa0003e0 && d<31 && m<31 then some (.mov d m)
  else if w &&& 0xffe00000 == 0x52800000 && d<31 then some (.movz d ((w >>> 5) % 65536))
  else if w &&& 0xffc0001f == 0xf100001f && s<31 then some (.cmp s ((w >>> 10) % 4096))
  else if w &&& 0xffc00000 == 0x91000000 && d<31 && s<31 then some (.add d s ((w >>> 10) % 4096))
  else if w &&& 0xffc0fc00 == 0xd340fc00 && d<31 && s<31 then some (.lsr d s ((w >>> 16) % 64))
  else if w &&& 0xff00001f == 0x54000003 then Op.blo <$> target19 pc w
  else if w &&& 0xff000000 == 0x34000000 && d<31 then Op.cbz32 d <$> target19 pc w
  else if w &&& 0xff000000 == 0xb5000000 && d<31 then Op.cbnz64 d <$> target19 pc w
  else none

def decodeAll (words : List Nat) : Option (List Op) := words.zipIdx.mapM fun (w, pc) => decode pc w

abbrev Regs := Nat → Nat

def write (regs : Regs) (d v i : Nat) := if i=d then v else regs i

-- Fuel counts individual instructions, including the final RET. A taken branch
-- outside the function or an exhausted fuel bound returns false.
def returnsIn (code : List Op) : Nat → Nat → Regs → Bool → Bool
  | 0, _, _, _ => false
  | fuel+1, pc, regs, lo =>
    match code[pc]? with
    | some .ret => true
    | some (.mov d s) => returnsIn code fuel (pc+1) (write regs d (regs s)) lo
    | some (.movz d v) => returnsIn code fuel (pc+1) (write regs d v) lo
    | some (.cmp s v) => returnsIn code fuel (pc+1) regs (decide (regs s < v))
    | some (.add d s v) => returnsIn code fuel (pc+1) (write regs d ((regs s+v)%2^64)) lo
    | some (.lsr d s k) => returnsIn code fuel (pc+1) (write regs d (regs s/2^k)) lo
    | some (.blo t) => if lo then returnsIn code fuel t regs lo else returnsIn code fuel (pc+1) regs lo
    | some (.cbz32 r t) => if regs r % 2^32 = 0 then returnsIn code fuel t regs lo else returnsIn code fuel (pc+1) regs lo
    | some (.cbnz64 r t) => if regs r ≠ 0 then returnsIn code fuel t regs lo else returnsIn code fuel (pc+1) regs lo
    | none => false

def plain : List Op :=
  [.cmp 0 128, .blo 9, .mov 8 0, .movz 0 1, .lsr 9 8 14, .lsr 8 8 7,
   .add 0 0 1, .cbnz64 9 4, .ret, .movz 0 1, .ret]
def selected : List Op :=
  [.cbz32 0 9, .movz 0 1, .cmp 1 128, .blo 8, .lsr 8 1 14, .lsr 1 1 7,
   .add 0 0 1, .cbnz64 8 4, .ret, .movz 0 8, .ret]

theorem plain_progress (r : Regs) (lo : Bool) (h : r 0 < 2^64) :
    returnsIn plain 41 0 r lo = true := by
  simp [returnsIn, plain, write, Nat.div_div_eq_div_mul]
  omega

theorem selected_progress (r : Regs) (lo : Bool) (h : r 1 < 2^64) :
    returnsIn selected 41 0 r lo = true := by
  simp [returnsIn, selected, write, Nat.div_div_eq_div_mul]
  omega

theorem self_branch_stuck (code : List Op) (pc r : Nat) (regs : Regs) (lo : Bool)
    (branch : code[pc]? = some (.cbnz64 r pc)) (nz : regs r ≠ 0) (fuel : Nat) :
    returnsIn code fuel pc regs lo = false := by
  induction fuel with
  | zero => rfl
  | succ n ih => simp [returnsIn, branch, nz, ih]

end Norito.Release.Progress
