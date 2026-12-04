namespace Norito.Release.TextImports

open Norito.Native.Flow

def limit := 2^64

def Within (base capacity address n : Nat) : Prop :=
  base ≤ address ∧ address+n ≤ base+capacity ∧ base+capacity < limit

def Apart (a an b bn : Nat) : Prop := a+an ≤ b ∨ b+bn ≤ a

structure Args where
  dst : Nat
  src : Nat
  n : Nat
  deriving DecidableEq

def MoveDomain (a : Args) (dst capacity src size : Nat) : Prop :=
  Within dst capacity a.dst a.n ∧ Within src size a.src a.n

def CopyDomain (a : Args) (dst capacity src size : Nat) : Prop :=
  MoveDomain a dst capacity src size ∧ Apart a.dst a.n a.src a.n

def ops3 (base rd rn rm : Nat) := base + rd + 32*rn + 65536*rm

def condTarget (pc word cond : Nat) : Option Nat := do
  guard (word &&& 0xff00001f == 0x54000000+cond)
  target pc (bits word 5 19) 19

def blTarget (pc word : Nat) : Option Nat := do
  guard (word >>> 26 == 37)
  target pc (bits word 0 26) 26

structure Arms where
  equal : Nat
  memcpy : Nat
  memmove : Nat
  forward : Nat
  deriving DecidableEq

-- Decode both SUB orders, the NZCV-updating SUBS, CSEL HI, CMP, B.HS,
-- and the final CMP/B.LS. All operand identities come from the machine word.
def decodeDispatch (pc d s n : Nat) (code : List Nat) : Option Arms := do
  let [cmp1,eq,sub,subs,sel,cmpN,hs,cmp2,ls] := code | none
  let a := bits sub 0 5
  let b := bits subs 0 5
  guard ([d,s,n,a,b].all (· < 31) && a != b && ![d,s,n].contains a && ![d,s,n].contains b)
  guard (cmp1 == ops3 0xeb000000 31 d s && cmp1 == cmp2 &&
         sub == ops3 0xcb000000 a s d && subs == ops3 0xeb000000 b d s &&
         sel == ops3 0x9a808000 a b a && cmpN == ops3 0xeb000000 31 a n)
  return ⟨← condTarget (pc+4) eq 0, ← condTarget (pc+24) hs 2,
          ← condTarget (pc+32) ls 9, pc+36⟩

def wsub (a b : Nat) := if b ≤ a then a-b else limit+a-b

def dispatch (arms : Arms) (a : Args) : Nat :=
  if a.dst = a.src then arms.equal else
  let x := wsub a.src a.dst
  let y := wsub a.dst a.src
  let chosen := if a.src < a.dst then y else x
  if a.n ≤ chosen then arms.memcpy else if a.dst ≤ a.src then arms.memmove else arms.forward

theorem dispatchDomain (r : Arms) (a : Args) (pos : 0 < a.n)
    (distinct : r.equal ≠ r.memcpy ∧ r.equal ≠ r.memmove ∧
      r.memcpy ≠ r.memmove ∧ r.forward ≠ r.memcpy ∧ r.forward ≠ r.memmove) :
    (dispatch r a = r.memcpy ↔ Apart a.dst a.n a.src a.n) ∧
    (dispatch r a = r.memmove ↔ a.dst < a.src ∧ a.src < a.dst+a.n) := by
  rcases a with ⟨d,s,n⟩
  simp only [dispatch, wsub, Apart] at *
  rcases distinct with ⟨_,_,_,_,_⟩
  repeat' first | omega | split

-- The call setup admits the MOV Xd,Xs alias of ORR Xd,XZR,Xs only.
def setup : List Nat → (Nat → Nat) → Option Args
  | [], regs => some ⟨regs 0, regs 1, regs 2⟩
  | w::ws, regs => do
    let d := bits w 0 5
    let s := bits w 16 5
    guard (w &&& 0xffe0ffe0 == 0xaa0003e0 && d < 31 && s < 31)
    setup ws (fun i => if i = d then regs s else regs i)

-- When the ABI passes disjoint object and reader loans, every accepted copy
-- inherits two nonwrapping initialized/writable ranges. Touching endpoints are valid.
theorem subloan (d cap off src size n : Nat)
    (loans : Apart d cap src size) (addresses : d+cap < limit ∧ src+size < limit)
    (fits : off ≤ cap ∧ n ≤ cap-off ∧ n ≤ size) :
    CopyDomain ⟨d+off,src,n⟩ d cap src size := by
  simp only [CopyDomain, MoveDomain, Within, Apart] at *
  omega

def width16 (w : Nat) : Option Nat := do
  guard (w &&& 0xffe0001f == 0x52800002)
  return bits w 5 16

def addSP (w rd : Nat) : Option Nat := do
  guard (w &&& 0xffc003ff == 0x910003e0+rd)
  return bits w 10 12

def subSP (w : Nat) : Option Nat := do
  guard (w &&& 0xff8003ff == 0xd10003ff)
  return bits w 10 12 * (if bits w 22 1 == 1 then 4096 else 1)

-- X0 retains the indirect Text result across its private initialization loop.
def emptyArgs (pair sub1 sub2 add mov : Nat) (sp result : Nat) : Option Args := do
  guard (pair == 0xa9be4ff4)
  let frame := 32+(← subSP sub1)+(← subSP sub2)
  return ⟨result, sp-frame+(← addSP add 1), ← width16 mov⟩

theorem constructorDomain (sp result : Nat) (stack : 65584 ≤ sp ∧ sp < limit)
    (dest : result+65544 < limit) (loans : Apart result 65544 (sp-65584) 65584) :
    CopyDomain ⟨result,sp-65584+8,65535⟩ result 65544 (sp-65584) 65584 := by
  simp only [CopyDomain, MoveDomain, Within, Apart] at *
  omega

-- The source pointer in X1 and remaining length in X2 stay representable
-- across an actual byte-count advance; subtraction cannot underflow.
theorem cursorRegisters (base size p n jump : Nat) (hw : base+size < limit)
    (span : p+n ≤ size) (step : jump ≤ n) :
    ((base+p+jump)%limit,n-jump) = (base+(p+jump),n-jump) ∧
    (p+jump)+(n-jump)=p+n := by
  rw [Nat.mod_eq_of_lt (by omega : base+p+jump < limit)]
  constructor <;> simp [Nat.add_assoc] <;> omega

-- These are the two cursor transitions in the vector path. Cursor offsets are
-- relative to the input loan. A tail begins after zero or more 64/16-byte steps.
inductive Cursor (start stop : Nat) : Nat → Nat → Prop
  | beginAt : Cursor start stop start (stop-start)
  | ascii {p n} : Cursor start stop p n → 64 ≤ n → Cursor start stop (p+64) (n-64)
  | vector {p n} : Cursor start stop p n → 16 ≤ n → Cursor start stop (p+16) (n-16)

theorem cursorExtent {start stop p n : Nat} (h : Cursor start stop p n) (span : start ≤ stop) :
    start ≤ p ∧ p+n = stop := by
  induction h <;> omega

def tailArgs (sub fp dest : Nat) (sp cursor n : Nat) : Option Args := do
  let frame ← subSP sub
  let fpoff ← addSP fp 29
  guard (dest &&& 0xffc003ff == 0xd10003a0)
  return ⟨sp-frame+fpoff-bits dest 10 12,cursor,n⟩

theorem tailDomain (base size start stop p n sp frame slot : Nat) (walk : Cursor start stop p n)
    (source : start ≤ stop ∧ stop ≤ size ∧ base+size < limit)
    (stack : frame ≤ sp ∧ sp < limit ∧ slot+16 ≤ frame)
    (loans : Apart (sp-frame) frame base size) (remaining : 0 < n ∧ n < 16) :
    CopyDomain ⟨sp-frame+slot,base+p,n⟩ (sp-frame+slot) 16 base size := by
  obtain ⟨_, _⟩ := cursorExtent walk source.1
  simp only [CopyDomain, MoveDomain, Within, Apart] at *
  omega

structure Roots where
  emptyOrInvalid : Nat
  fast : Nat
  deriving DecidableEq

-- Decode the entire entry blocks through the first nonempty scan, empty
-- return, or invalid-span return. A false guard in valid_utf8 is tested
-- again with identical arguments before the original scalar fallback.
def validPrelude (base : Nat) (ws : List Nat) (atByte finish size : Nat) : Option Nat := do
  let [a,b,c,d,e,f,cmp1,lo,cmp2,hi,subs,ne,yes,br,no,cmp3,lo2,cmp4,hi2] := ws | none
  guard ([a,b,c,d,e,f] == [0xd10203ff,0xa9077bfd,0x9101c3fd,0x3dc00000,0x3c9e03a0,0xf85e83a8])
  guard (cmp1 == 0xeb01005f && cmp2 == 0xeb08005f && subs == 0xeb010042 &&
         yes == 0x52800020 && no == 0x52800000 && br >>> 26 == 5 && cmp3 == cmp1 && cmp4 == cmp2)
  guard ((← condTarget (base+28) lo 3) == base+56 && (← condTarget (base+36) hi 8) == base+56)
  let fast ← condTarget (base+44) ne 1
  let exitZero ← target (base+52) (bits br 0 26) 26
  let exitLo ← condTarget (base+64) lo2 3
  let exitHi ← condTarget (base+72) hi2 8
  if finish < atByte || size < finish then
    return (if finish < atByte then exitLo else if size < finish then exitHi else base+76)
  return (if finish-atByte != 0 then fast else exitZero)

def wordsPrelude (base : Nat) (ws : List Nat) (atByte finish size : Nat) : Option Nat := do
  let [a,b,c,d,e,f,g,h,subs,lo,cmp,hi,diff,ne,yes] := ws | none
  guard ([a,b,c,d,e,f,g,h] == [0xd10283ff,0xa9065ff8,0xa90757f6,0xa9084ff4,
    0xa9097bfd,0x910243fd,0xaa0103f3,0xa9405815])
  guard (subs == 0xeb010057 && cmp == 0xeb16005f && diff == 0xeb130042 && yes == 0x52800020)
  let under ← condTarget (base+36) lo 3
  let over ← condTarget (base+44) hi 8
  let fast ← condTarget (base+52) ne 1
  return (if finish < atByte then under else if size < finish then over
          else if finish-atByte != 0 then fast else base+60)

-- depthAt returns none for an omitted instruction. A successful block proof
-- closes every normal intra-routine successor over the retained points.
def closedWord (env : Env) (depthAt : Nat → Option Nat) (lo hi pc w d : Nat) : Bool :=
  depthAt pc == some d &&
  match eval env lo hi w ⟨pc,d⟩ with
  | none => false
  | some events => events.all fun event => match event with
    | .localStep n => depthAt n.pc == some n.depth
    | .ret depth => depth == 0
    | _ => false

def closedBlock (env : Env) (depthAt : Nat → Option Nat) (lo hi pc : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (w,d)::ws => closedWord env depthAt lo hi pc w d && closedBlock env depthAt lo hi (pc+4) ws

-- Track the private frame as entry-SP-relative storage. The external descriptor
-- reads use the input loan, which is disjoint from all private stores.
structure Marshal where
  regs : Nat → Nat
  sp : Nat
  privateWords : Nat → Nat
  q0 : Nat × Nat

def setNat (f : Nat → Nat) (key v : Nat) := fun r => if r = key then v else f r

def marshalOp (read : Nat → Nat) (s : Marshal) (w : Nat) : Option Marshal := do
  let d := bits w 0 5
  let n := bits w 5 5
  let m := bits w 16 5
  if let some bytes := subSP w then return {s with sp := s.sp-bytes}
  if w &&& 0xffc003e0 == 0xa90003e0 then
    guard (bits w 15 7 < 64 && d < 31 && bits w 10 5 < 31)
    let atWord := s.sp+8*bits w 15 7
    return {s with privateWords := setNat (setNat s.privateWords atWord (s.regs d))
                                      (atWord+8) (s.regs (bits w 10 5))}
  if let some off := addSP w d then
    guard (d < 31)
    return {s with regs := setNat s.regs d (s.sp+off)}
  if w &&& 0xfffffc1f == 0x3dc00000 then
    guard (n < 31)
    return {s with q0 := (read (s.regs n),read (s.regs n+8))}
  if w == 0x3d8003e0 then
    return {s with privateWords := setNat (setNat s.privateWords s.sp s.q0.1) (s.sp+8) s.q0.2}
  if w &&& 0xffc003e0 == 0xf94003e0 then
    guard (d < 31)
    return {s with regs := setNat s.regs d (s.privateWords (s.sp+8*bits w 10 12))}
  if w &&& 0xffe0ffe0 == 0xaa0003e0 then
    guard (d < 31 && m < 31)
    return {s with regs := setNat s.regs d (s.regs m)}
  if w == 0xd2800001 then return {s with regs := setNat s.regs 1 0}
  none

def marshal (read : Nat → Nat) (before : Marshal) (ws : List Nat) : Option (Args × (Nat × Nat)) := do
  let s ← ws.foldlM (marshalOp read) before
  return (⟨s.regs 0, s.regs 1, s.regs 2⟩,
    (s.privateWords (s.regs 0),s.privateWords (s.regs 0+8)))

-- The UBFM shift and CBZ decide whether the validator block runs.
def assignCalls (pc w br n : Nat) : Option Nat := do
  guard (w == 0xd350fe88 && br &&& 0xff00001f == 0xb4000008)
  let shortTarget ← target (pc+4) (bits br 5 19) 19
  return (if n/65536 = 0 then shortTarget else pc+8)

end Norito.Release.TextImports
