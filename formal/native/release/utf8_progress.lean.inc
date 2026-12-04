namespace Norito.Release.Utf8Progress
open Norito.Native.Flow

inductive Op where
  | next (pc : Nat)
  | choose (yes no : Nat)
  | atLeast (k yes no : Nat)
  | subtract (k next : Nat)
  | libc (next : Nat)
  | scalar
  | ret
  deriving DecidableEq, BEq, Inhabited, Repr

-- The projection retains every write to X2, every control transfer, and all
-- tests governing them. Non-counting instructions do not write X2 or PC.
def quiet (w : Nat) : Bool :=
  w &&& 0xffe08400 == 0x6e000000 || w &&& 0xfff8fc00 == 0x6f080400 ||
  [0x4e000000,0x4e201c00,0x4ea01c00,0x6e201c00,0x6e203400].contains (w &&& 0xffe0fc00) ||
  w &&& 0xfffffc00 == 0x6e30a800 || w &&& 0xfff8fc00 == 0x4f00e400 ||
  w &&& 0xffffffe0 == 0x6f00e400 || w &&& 0x9f00001f == 0x90000008 ||
  w &&& 0xffc003e0 == 0x3dc00100 ||
  [0xf85e03a8,0x8b010101,0xad400420,0xad410821,0x1e260008,0x91010021,0x3cc10434,
   0x3c9f03a0,0xd10043a0,0x3c9d03b0,0xad0147f2,0xad004ff4,0xad404ff4,0xad4147f2,
   0x3cdd03b0,0x3cdf03a0,0x72001d1f,0x1a9f17e0,0xa9477bfd,0x910203ff,0x52800020,0x52800028].contains w

-- A CMP X2,#imm and its immediately following B.cond are a two-word
-- transition. The authenticated successor inventory forbids entry at the
-- branch word by itself. The high-bit test is nondeterministic over input bytes.
def decode (raw : Array Nat) (base memcpy scalarPC pc : Nat) : Option Op := do
  let i := (pc-base)/4
  let w ← raw[i]?
  if pc == scalarPC then
    guard (w == 0x38c01429)
    return .scalar
  if w == 0xd65f03c0 then return .ret
  if w &&& 0xffc003ff == 0xf100005f then
    let k := bits w 10 12
    let b ← raw[i+1]?
    guard (b &&& 0xff000010 == 0x54000000)
    let t ← target (pc+4) (bits b 5 19) 19
    match b%16 with
    | 2 => return .atLeast k t (pc+8)
    | 3 => return .atLeast k (pc+8) t
    | 8 => return .atLeast (k+1) t (pc+8)
    | _ => none
  else if w &&& 0xffc003ff == 0xd1000042 then return .subtract (bits w 10 12) (pc+4)
  else if w &&& 0xfff8001f == 0x37380008 then
    return .choose (← target pc (bits w 5 14) 14) (pc+4)
  else if w &&& 0xff00001f == 0xb4000002 then
    return .atLeast 1 (pc+4) (← target pc (bits w 5 19) 19)
  else if w >>> 26 == 5 then return .next (← target pc (bits w 0 26) 26)
  else if w >>> 26 == 37 then
    guard ((← target pc (bits w 0 26) 26) == memcpy)
    return .libc (pc+4)
  else if quiet w then return .next (pc+4)
  else none

structure Row where
  op : Op
  low : Nat
  high : Nat
  credit : Nat
  live : Bool
  deriving DecidableEq, Inhabited

inductive Outcome where
  | next (pc n : Nat)
  | returned
  | short
  deriving DecidableEq

def eval : Op → Nat → Bool → BitVec 64 → Outcome
  | .next pc,n,_,_ => .next pc n
  | .libc pc,_,_,clobber => .next pc clobber.toNat
  | .choose yes no,n,b,_ => .next (if b then yes else no) n
  | .atLeast k yes no,n,_,_ => .next (if k ≤ n then yes else no) n
  | .subtract k pc,n,_,_ => .next pc ((n + 2^64-k) % 2^64)
  | .ret,_,_,_ => .returned
  | .scalar,_,_,_ => .short

def rank (scale : Nat) (r : Row) (n : Nat) := (if r.live then scale*n else 0)+r.credit

def Permitted (tab : Nat → Option Row) (scale : Nat) (r : Row) (n : Nat) : Outcome → Prop
  | .returned => True
  | .short => 0 < n ∧ n < 16
  | .next pc m => ∃ t, tab pc = some t ∧ t.low ≤ m ∧ m ≤ t.high ∧
      rank scale t m < rank scale r n

def Safe (tab : Nat → Option Row) (scale : Nat) (r : Row) : Prop :=
  ∀ (n : Nat) (high : Bool) (clobber : BitVec 64), r.low ≤ n → n ≤ r.high → Permitted tab scale r n (eval r.op n high clobber)

-- Exit includes the actual RET or the established scalar-entry domain.
-- A returned Darwin memcpy counts as an atomic call, with its internal time
-- supplied by the Darwin contract. No later instruction depends on X2.
def Reaches (tab : Nat → Option Row) : Nat → Nat → Nat → Prop
  | 0,_,_ => False
  | fuel+1,pc,n => ∃ r, tab pc = some r ∧ ∀ (b : Bool) (clobber : BitVec 64),
    match eval r.op n b clobber with
    | .returned => True
    | .short => 0 < n ∧ n < 16
    | .next q m => Reaches tab fuel q m

theorem exits (tab : Nat → Option Row) (scale : Nat)
    (safe : ∀ pc r, tab pc = some r → Safe tab scale r) :
    ∀ fuel pc n r, tab pc = some r → r.low ≤ n → n ≤ r.high →
      rank scale r n < fuel → Reaches tab fuel pc n := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro pc n r atPC lo hi budget
    refine ⟨r,atPC,?_⟩
    intro b clobber
    have h := safe _ _ atPC n b clobber lo hi
    cases eq : eval r.op n b clobber with
    | returned => trivial
    | short => simpa [eq,Permitted] using h
    | next q m =>
      rw [eq] at h
      obtain ⟨t,ht,lt,ut,rk⟩ := h
      exact ih q m t ht lt ut (by omega)

end Norito.Release.Utf8Progress
