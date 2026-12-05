namespace Norito.Release.PrefixControl
open Norito.Native.Flow Norito.Release.Bounds

inductive Op where
  | ret | go (n q : Nat) | choose (n a b : Nat) | loadByte (a b c : Nat)
  deriving Repr, DecidableEq

def key (pc shiftIndex byteClass : Nat) := 256*pc+4*shiftIndex+byteClass

def classify (b : BitVec 8) := if b = 1 then 1 else if b.toNat ≥ 128 then 2 else 0

theorem byteCases : ∀ b : BitVec 8, (classify b = 1 ↔ b = 1) ∧
    (classify b = 2 ↔ b.getLsbD 7 = true) := by decide +kernel

theorem shiftCases : ∀ i : Fin 11, (BitVec.ofNat 32 (7*i.val) + 7).toNat = 7*(i.val+1) ∧
    (BitVec.ofNat 64 (7*i.val) = 63 ↔ i.val = 9) := by decide +kernel

-- X13 is initialized to zero and W13 increments by seven. The compact loop
-- keeps only that index and the last loaded byte's one/continuation class.
-- Other loops are absent. Outside the compact fragment all branch choices are
-- unconstrained, including fixed-width exceptional bounds checks.
def program (raw : Array Nat) (base state : Nat) : Option Op := do
  let pc := state / 256
  let i := (state % 256) / 4
  let b := state % 4
  guard (pc ≥ base && (pc-base)%4 == 0 && i ≤ 10 && b ≤ 2)
  let j := (pc-base)/4
  let w ← raw[j]?
  let inside := fun q => base+36 ≤ q && q < base+104
  let localKey := fun q => if inside q then key q i b else key q 0 0
  let outerKey := fun q => if inside q && q != base+36 then none else some (key q 0 0)
  if inside pc then
    match pc - base with
    | 36 => guard (w == 0xd280000d); return .go 1 (key (pc+4) 0 0)
    | 40 | 44 | 48 | 72 | 76 | 80 | 92 =>
      let expected := match pc-base with
        | 40 => 0xd280000a | 44 => 0xaa2103eb | 48 => 0x8b010129 | 72 => 0x924019cf
        | 76 => 0x9acd21f0 | 80 => 0xaa0a020a | _ => 0xd100056b
      guard (w == expected); return .go 1 (localKey (pc+4))
    | 52 => guard (w == 0x3840152e); return .loadByte (key (pc+4) i 0) (key (pc+4) i 1) (key (pc+4) i 2)
    | 56 | 64 =>
      let shiftCmp := pc-base == 56
      guard (w == (if shiftCmp then 0xf100fdbf else 0x710005df))
      let br ← raw[j+1]?
      guard (br &&& 0xff00001f == 0x54000001)
      let dst ← target (pc+4) (bits br 5 19) 19
      let taken := if shiftCmp then 7*i != 63 else b != 1
      return .go 2 (localKey (if taken then dst else pc+8))
    | 84 =>
      guard (w &&& 0xfff8001f == 0x3638000e)
      let dst ← target pc (bits w 5 14) 14
      return .go 1 (localKey (if b == 2 then pc+4 else dst))
    | 88 =>
      guard (w == 0x11001dad || w == 0x110001ad)
      return .go 1 (key (pc+4) (i + (if w == 0x11001dad then 1 else 0)) b)
    | 96 =>
      guard (w == 0xf100058c)
      let br ← raw[j+1]?
      guard (br &&& 0xff00001f == 0x54000001)
      let dst ← target (pc+4) (bits br 5 19) 19
      return .choose 2 (localKey (pc+8)) (localKey dst)
    | _ => none
  else
    guard (i == 0 && b == 0)
    let op ← decode ⟨#[],#[],#[],#[]⟩ false base (base+4*raw.size) pc w
    match op with
    | .ret => return .ret
    | .go q => return .go 1 (← outerKey q)
    | .choose a b => return .choose 1 (← outerKey a) (← outerKey b)
    | _ => none

def step (branch : Bool) (byte : BitVec 8) : Op → Option (Nat × Nat)
  | .ret => none
  | .go n q => some (n,q)
  | .choose n a b => some (n,if branch then a else b)
  | .loadByte a b c => some (1,match classify byte with | 1 => b | 2 => c | _ => a)

def safe (r : Nat → Nat) (p n q : Nat) := 0 < r q && n+r q ≤ r p && 0<n

def fits (r : Nat → Nat) (p : Nat) : Op → Bool
  | .ret => 0 < r p
  | .go n q => safe r p n q
  | .choose n a b => safe r p n a && safe r p n b
  | .loadByte a b c => safe r p 1 a && safe r p 1 b && safe r p 1 c

def checked (raw : Array Nat) (base : Nat) (tab : Table) :=
  validates (fun p _ => ((program raw base p).map (fits (creditAt tab) p)).getD false) tab

inductive Run (prog : Nat → Option Op) (branch : Nat → Bool) (byte : Nat → BitVec 8) : Nat → Nat → Prop where
  | ret {p} (fetched : prog p = some .ret) : Run prog branch byte p 1
  | next {p op n q dt} (fetched : prog p = some op) (exec : step (branch p) (byte p) op = some (n,q))
      (afterStep : Run prog branch byte q dt) : Run prog branch byte p (n+dt)

theorem finish {raw base tab} (cert : checked raw base tab = true) (branch : Nat → Bool) (byte : Nat → BitVec 8)
    (p : Nat) (known : 0 < creditAt tab p) : ∃ n, Run (program raw base) branch byte p n ∧ n ≤ creditAt tab p := by
  let r := creditAt tab
  suffices aux : ∀ bound p, 0 < r p → r p ≤ bound → ∃ n, Run (program raw base) branch byte p n ∧ n ≤ r p from
    aux (r p) p known (Nat.le_refl _)
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    intro p pos cap
    have ok := found tab p cert pos
    change ((program raw base p).map (fits r p)).getD false = true at ok
    cases instruction : program raw base p with
    | none => simp [instruction] at ok
    | some op =>
      simp only [instruction,Option.map_some,Option.getD_some] at ok
      have take {n q} (chosen : step (branch p) (byte p) op = some (n,q)) (s : safe r p n q = true) :
          ∃ dt, Run (program raw base) branch byte p dt ∧ dt ≤ r p := by
        simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at s
        obtain ⟨dt,rest,budget⟩ := ih (r q) (by omega) q s.1.1 (Nat.le_refl _)
        exact ⟨_,.next instruction chosen rest,by omega⟩
      cases op with
      | ret => exact ⟨1,.ret instruction,by omega⟩
      | go n q => exact take rfl ok
      | choose n a b =>
        cases sel : branch p <;> simp_all [step,fits]
      | loadByte a b c =>
        simp only [fits,Bool.and_eq_true] at ok
        generalize h : classify (byte p) = v
        cases v with
        | zero => exact take (by simp [step,h]) ok.1.1
        | succ v => cases v with
          | zero => exact take (by simp [step,h]) ok.1.2
          | succ v => cases v with
            | zero => exact take (by simp [step,h]) ok.2
            | succ n => exact take (by simp [step,h]) ok.1.1

end Norito.Release.PrefixControl
