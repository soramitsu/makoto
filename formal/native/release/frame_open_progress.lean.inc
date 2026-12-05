open Norito.Native.Flow Norito.Release.Bounds

def paddingShape (code : Array Nat) (base head : Nat) : Option (Nat × Nat) := do
  guard (base ≤ head && (head-base)%4 == 0)
  let i := (head-base)/4
  let ld ← code[i]?
  guard (ld == 0x3840150a || ld == 0x3840152a)
  let counter := if ld == 0x3840150a then 9 else 8
  let reject ← code[i+1]?
  guard (reject &&& 0xff00001f == 0x3500000a)
  guard (code[i+2]? == some (0xf1000400+counter*33))
  let back ← code[i+3]?
  guard (back &&& 0xff00001f == 0x54000001 && target (head+12) (bits back 5 19) 19 == some head)
  return (head+16, ← target (head+4) (bits reject 5 19) 19)

def claimOf {p : Prop} (_ : p) := p
inductive Event where
  | instruction (op : Transfer)
  | padding (allZero reject : Nat)
  deriving DecidableEq

def fetch (pc : Nat) : Option Event := do
  guard (start ≤ pc && (pc-start)%4 == 0)
  if pc = head then
    let (yes,no) ← paddingShape raw start pc
    return .padding yes no
  return .instruction (← decode env false start (start+4*raw.size) pc (← raw[(pc-start)/4]?))

inductive Done : Nat → Prop where
  | ret (p) : fetch p = some (.instruction .ret) → Done p
  | go (p q) : fetch p = some (.instruction (.go q)) → Done q → Done p
  | choose (p a b) : fetch p = some (.instruction (.choose a b)) → Done a → Done b → Done p
  | call (p d q) : fetch p = some (.instruction (.call d q)) → Child p d → Done q → Done p
  | padding (p a b) : fetch p = some (.padding a b) →
      (∀ read addr n, ∃ result cost, ByteScan.Scans 2 4 read addr (n+1) result cost ∧ cost ≤ 4*(n+1) ∧
         (result = true ↔ ∀ i, i < n+1 → read (addr+i) = 0)) →
      Loans → Done a → Done b → Done p
