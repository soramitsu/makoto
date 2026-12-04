def matchShape (raw : Array Nat) (start head : Nat) : Option (Nat × Nat) := do
  guard (start ≤ head && (head-start)%4 == 0)
  let i := (head-start)/4
  let w ← raw[i]?
  guard (w == 0x3840156c || w == 0x3840154c)
  let count := if w == 0x3840156c then 10 else 11
  guard (raw[i+1]? == some 0x3840152d && raw[i+2]? == some 0x6b0d019f)
  let diff ← raw[i+3]?
  guard (diff &&& 0xff00001f == 0x54000001 && raw[i+4]? == some (0xf1000400+33*count))
  let back ← raw[i+5]?
  guard (back &&& 0xff00001f == 0x54000001 && target (head+20) (bits back 5 19) 19 == some head)
  return (head+24, ← target (head+12) (bits diff 5 19) 19)

def mismatch (s t : Nat → UInt8) (a b i : Nat) : UInt8 :=
  if s (a+i) = t (b+i) then 0 else 1

def AllTagsCompared := ∀ bytes tag a b n, ∃ eq cost,
  ByteScan.Scans 4 6 (mismatch bytes tag a b) 0 (n+1) eq cost ∧ cost ≤ 6*(n+1) ∧
  (eq = true ↔ ∀ i, i < n+1 → bytes (a+i) = tag (b+i))

theorem compared : AllTagsCompared := by
  intro bytes tag a b n
  obtain ⟨eq,cost,ran,within,all⟩ := ByteScan.scanned 4 6 (by decide) (mismatch bytes tag a b) 0 n
  exact ⟨eq,cost,ran,within,by simpa [mismatch] using all⟩

inductive Event where
  | machine (step : Transfer)
  | compare (equal different : Nat)
  deriving DecidableEq

def fetch (pc : Nat) : Option Event := do
  guard (start ≤ pc && (pc-start)%4 == 0)
  if pc = head then
    let (equal,different) ← matchShape raw start pc
    return .compare equal different
  return .machine (← Norito.Release.Bounds.decode env false start (start+4*raw.size) pc (← raw[(pc-start)/4]?))

inductive Done : Nat → Prop where
  | ret (p) : fetch p = some (.machine .ret) → Done p
  | go (p q) : fetch p = some (.machine (.go q)) → Done q → Done p
  | choose (p l r) : fetch p = some (.machine (.choose l r)) → Done l → Done r → Done p
  | call (p d q) : fetch p = some (.machine (.call d q)) → Child p d → Done q → Done p
  | compare (p l r) : fetch p = some (.compare l r) → AllTagsCompared → Loans → Done l → Done r → Done p
