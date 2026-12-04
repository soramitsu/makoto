import LinkSlotMemory

namespace Norito.Release.CrcSlot
open Norito.Release.LinkSlotMemory
open Norito.Native.Flow (bits)

inductive Op where
  | idle | forget | fromTemp
  | tmpSub (n : Nat) | consume (n : Nat) | advance (n : Nat)
  | cmpLeft (n : Nat) | cmpTemp (n : Nat)
  | store (pc off width post : Nat)
  | jump (dst : Nat) | branch (cc dst : Nat)
  deriving DecidableEq, Repr

private def target (p field width : Nat) : Nat :=
  if field < 2^(width-1) then p+field else p-(2^width-field)

/-- Exact projection of the CRC middle onto the copying cursor, remaining length,
    temporary counter, unsigned branch flags, and destination writes. -/
def decode (p w : Nat) : Option Op := Id.run do
  let rd := bits w 0 5
  let rn := bits w 5 5
  let i := bits w 10 12
  let h := w &&& 0xffc00000
  let a := w &&& 0xffe0fc00
  let u := w &&& 0xfffffc00
  if w >>> 26 == 5 then return some (.jump (target p (bits w 0 26) 26))
  if w &&& 0xff000010 == 0x54000000 then
    let cc := bits w 0 4
    if [3,8,9].contains cc then return some (.branch cc (target p (bits w 5 19) 19))
    return none
  if h == 0xf1000000 then
    if rn == 13 && rd == 15 then return some (.tmpSub i)
    if rn == 13 && rd == 31 then return some (.cmpLeft i)
    if rn == 15 && rd == 31 then return some (.cmpTemp i)
    return none
  if h == 0x91000000 && rn == rd then
    if rd == 11 then return some (.advance i)
    if rd == 10 then return some .idle
  if h == 0xd1000000 && rn == 13 && rd == 13 then return some (.consume i)
  if w == 0xaa0f03ed then return some .fromTemp
  if [0xd2800000,0xf2800000].contains (w &&& 0xff800000) then
    if rd == 15 then return some .forget
    if rd != 11 && rd != 13 then return some .idle
    return none
  if [0x3d800000,0x3c800000,0xad000000].contains h then
    match decodeWrite w with
    | some (.immediate 11 off width) =>
      if off < 0 then return none
      if h == 0x3c800000 then
        if w &&& 0xffffffe0 != 0x3c810560 then return none
        return some (.store p off.toNat width 16)
      return some (.store p off.toNat width 0)
    | _ => return none
  if [0x0ee0e000,0x4ee0e000,0x6e201c00,0x2e201c00].contains a ||
      [0x9e670000,0x4e080c00].contains u || w == 0x4e180421 then return some .idle
  if [0x4e183c00,0x9e660000].contains u && ![11,13,15].contains rd then return some .idle
  if w == 0xca090108 then return some .idle
  if [0x3dc00000,0xad400000].contains h then return some .idle
  if h == 0x3cc00000 && w &&& 0xffffffe0 == 0x3cc10540 then return some .idle
  return none

def project (p : Nat) : List Nat → Option (List Op)
  | [] => some []
  | w::ws => do
    let op ← decode p w
    let rest ← project (p+1) ws
    return if op == .idle then rest else op::rest

structure St where
  used : Int
  left : Int
  temp : Int
  diff : Int

def limit : Int := 2^64-1

/-- The temporary is an integer lift modulo 2^64. A consumer must establish
    that its lift is in range before making an unsigned comparison or using it
    as a remaining byte count. -/
def applyOp (s : St) (havoc : Int) : Op → St
  | .forget => {s with temp := havoc}
  | .tmpSub k => {s with temp := s.left-k, diff := s.left-k}
  | .cmpLeft k => {s with diff := s.left-k}
  | .cmpTemp k => {s with diff := s.temp-k}
  | .consume k => {s with left := s.left-k}
  | .advance k => {s with used := s.used+k}
  | .fromTemp => {s with left := s.temp}
  | .store _ _ _ post => {s with used := s.used+post}
  | _ => s

def admissible (n : Int) (s : St) : Op → Prop
  | .cmpTemp _ | .fromTemp => 0 ≤ s.temp ∧ s.temp ≤ limit
  | .consume k => (k : Int) ≤ s.left
  | .advance k => s.used+k ≤ n
  | .store _ off width post =>
    0 ≤ s.used+off ∧ s.used+off+width ≤ n ∧ s.used+post ≤ n
  | _ => True

def advance (s : St) (h : Nat → Int) : List Op → St
  | [] => s
  | op::ops => advance (applyOp s (h ops.length) op) h ops

def safe (n : Int) (s : St) (h : Nat → Int) : List Op → Prop
  | [] => True
  | op::ops => admissible n s op ∧ safe n (applyOp s (h ops.length) op) h ops

def next (fall : Nat) (s : St) (h : Nat → Int) : List Op → Nat
  | [] => fall
  | (.jump t)::_ => t
  | (.branch c t)::_ => if (if c == 3 then s.diff < 0 else if c == 8 then 0 < s.diff else s.diff ≤ 0) then t else fall
  | op::ops => next fall (applyOp s (h ops.length) op) h ops

/-- Each event is attached to its physical store instruction, including the
    old base of a post-indexed write. -/
def events (s : St) (h : Nat → Int) : List Op → List (Nat × Int × Nat)
  | [] => []
  | op::ops =>
    let later := events (applyOp s (h ops.length) op) h ops
    match op with
    | .store p off width _ => (p,s.used+off,width)::later
    | _ => later

theorem eachFits {n s h ops} (ok : safe n s h ops) {pc lo width}
    (member : (pc,lo,width) ∈ events s h ops) : 0 ≤ lo ∧ lo+width ≤ n := by
  induction ops generalizing s with
  | nil => simp [events] at member
  | cons op ops ih =>
    obtain ⟨now,later⟩ := ok
    cases op <;> simp only [events,List.mem_cons,Prod.mk.injEq] at member
    all_goals first | exact ih later member | skip
    rcases member with ⟨_,rfl,rfl⟩ | right
    · exact ⟨now.1, now.2.1⟩
    · exact ih later right

theorem savedAt {n s h ops} (ok : safe n s h ops) {pc off width}
    (member : (pc,off,width) ∈ events s h ops) {base top : Int} {a b : Int → α}
    (loan : base+n ≤ top-8 ∨ top ≤ base)
    (effect : writesWithin a b (base+off) (base+off+width)) : savedBytes a b top := by
  have fit := eachFits ok member
  apply inLoan effect (lo := base) (hi := base+n) _ loan
  omega

end Norito.Release.CrcSlot
