namespace Norito.Native.ShaStream
open Norito.Native.Flow

inductive Op
  | subOne | addOne | compare (k : Nat) | ifEq (t : Nat) | ifBlock (t : Nat)
  | jump (t : Nat) | next | readByte
  deriving DecidableEq

/-- The projection tracks the byte cursor's iteration counter. A returning call
preserves it because it is in X19–X28. Both block-full branch choices are admitted. -/
def decode (start pc w count compressor : Nat) : Option Op := do
  guard (19 ≤ count && count ≤ 28)
  let rd := bits w 0 5
  let rn := bits w 5 5
  let jumpTo := fun (n width : Nat) => do
    let dest ← target pc n width
    guard (start ≤ dest)
    return (dest-start)/4
  if w == (0xf1000400 ||| (count <<< 5) ||| count) then return .subOne
  if w == (0x91000400 ||| (count <<< 5) ||| count) then return .addOne
  if w &&& 0xffc003ff == (0xf100001f ||| (count <<< 5)) then return .compare (bits w 10 12)
  if w &&& 0xff00001f == 0x54000000 then return .ifEq (← jumpTo (bits w 5 19) 19)
  if w &&& 0xff00001f == 0x54000001 then return .ifBlock (← jumpTo (bits w 5 19) 19)
  if w &&& 0xfc000000 == 0x14000000 then return .jump (← jumpTo (bits w 0 26) 26)
  if w &&& 0xfc000000 == 0x94000000 then
    guard (target pc (bits w 0 26) 26 == some compressor)
    return .next
  if (w &&& 0xfffffc1f == 0x3840140a && rn != count) ||
      w &&& 0xffe0fc1f == 0x3860680a then return .readByte
  if w &&& 0xffe0fc1f == 0x3820680a then return .next -- STRB with no writeback
  if (rd == 0 || rd == 1) && (rn == 31 || rn == 29) &&
     [0x91000000,0xd1000000].contains (w &&& 0xffc00000) then return .next
  if [0x92401509,0x92401909,0x91000508,0xf101011f,0xf102011f,0xd2800008].contains w then return .next
  none

def lift (start count dest : Nat) (words : List Nat) : Option (List Op) :=
  words.zipIdx.mapM fun (w,i) => decode start (start+4*i) w count dest

def down : List Op := [.subOne,.ifEq 13,.next,.readByte,.next,.next,.next,.ifBlock 0,
  .next,.next,.next,.next,.jump 0]
def up (bound : Nat) : List Op := [.addOne,.compare bound,.ifEq 14,.next,.readByte,.next,
  .next,.next,.ifBlock 0,.next,.next,.next,.next,.jump 0]

structure State where
  pc : Nat
  n : Nat
  z : Bool

def W : Nat := 2^64

def step (ops : List Op) (branch : Bool) (s : State) : State :=
  let advance : State := { s with pc := s.pc+1 }
  match ops[s.pc]? with
  | some .subOne => let v := (s.n+W-1) % W
                    {advance with n := v, z := v == 0}
  | some .addOne => {advance with n := (s.n+1) % W}
  | some (.compare b) => {advance with z := s.n == b}
  | some (.ifEq t) => {s with pc := if s.z then t else s.pc+1}
  | some (.ifBlock t) => {s with pc := if branch then t else s.pc+1}
  | some (.jump t) => {s with pc := t}
  | some .next | some .readByte => advance
  | none => s

def phase (limit pc : Nat) := if pc == 0 then 0 else limit-pc

def downRank (s : State) := 13*s.n + phase 13 s.pc
def upRank (k : Nat) (s : State) := 14*(k-s.n) + phase 14 s.pc

def downInv (s : State) : Prop :=
  s.pc ≤ 13 ∧ s.n < W ∧ (s.pc = 1 → s.z = (s.n == 0)) ∧
  (s.pc ≠ 1 → s.pc ≠ 13 → 0 < s.n)

def upInv (k : Nat) (s : State) : Prop :=
  s.pc ≤ 14 ∧ s.n ≤ k ∧ k < W ∧ (s.pc = 2 → s.z = (s.n == k)) ∧
  (s.pc ≠ 1 → s.pc ≠ 2 → s.pc ≠ 14 → s.n < k)

def Descends (ops : List Op) (inv : State → Prop) (rank : State → Nat) : Prop :=
  ∀ s, inv s → s.pc ≠ ops.length → ∀ choice,
    inv (step ops choice s) ∧ rank (step ops choice s) < rank s

def ExitWithin (ops : List Op) : Nat → State → Prop
  | 0, s => s.pc = ops.length
  | k+1, s => s.pc = ops.length ∨ ∀ choice, ExitWithin ops k (step ops choice s)

theorem exits (h : Descends ops inv rank) (valid : inv s) (fuel : rank s ≤ n) :
    ExitWithin ops n s := by
  induction n generalizing s with
  | zero =>
    apply Classical.byContradiction
    intro stuck
    have := (h s valid stuck false).2
    omega
  | succ n ih =>
    by_cases done_ : s.pc = ops.length
    · exact Or.inl done_
    · exact Or.inr fun c => ih (h s valid done_ c).1 (by have := (h s valid done_ c).2; omega)

private theorem sub_mod (n : Nat) (pos : 0 < n) (bound : n < W) : (n+W-1)%W = n-1 := by
  have h : n+W-1 = n-1+W := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem down_descends : Descends down downInv downRank := by
  intro s inv running branch
  rcases s with ⟨pc,n,z⟩
  simp [down,downInv] at inv running
  have cases_ : pc=0 ∨ pc=1 ∨ pc=2 ∨ pc=3 ∨ pc=4 ∨ pc=5 ∨ pc=6 ∨ pc=7 ∨
      pc=8 ∨ pc=9 ∨ pc=10 ∨ pc=11 ∨ pc=12 := by omega
  rcases cases_ with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst pc <;>
    cases z <;> cases branch <;> simp_all [step,down,downInv,downRank,phase,sub_mod] <;> omega

theorem up_descends (k : Nat) : Descends (up k) (upInv k) (upRank k) := by
  intro s inv running branch
  rcases s with ⟨pc,n,z⟩
  simp [up,upInv] at inv running
  have cases_ : pc=0 ∨ pc=1 ∨ pc=2 ∨ pc=3 ∨ pc=4 ∨ pc=5 ∨ pc=6 ∨ pc=7 ∨
      pc=8 ∨ pc=9 ∨ pc=10 ∨ pc=11 ∨ pc=12 ∨ pc=13 := by omega
  rcases cases_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst pc <;> cases z <;> cases branch <;>
    simp_all [step,up,upInv,upRank,phase] <;>
    first | omega | (rw [Nat.mod_eq_of_lt (a := n+1) (b := W) (by omega)]; omega)

theorem down_bound (n : Nat) (z : Bool) (someBytes : 0 < n) (fits : n < W) :
    ExitWithin down (13*n+11) ⟨2,n,z⟩ := by
  exact exits down_descends (by simp [downInv, someBytes, fits]) (by simp [downRank, phase])

theorem up_bound (k n : Nat) (z : Bool) (someBytes : n < k) (fits : k < W) :
    ExitWithin (up k) (14*(k-n)+11) ⟨3,n,z⟩ := by
  exact exits (up_descends k) (by simp [upInv, someBytes, Nat.le_of_lt someBytes, fits])
    (by simp [upRank, phase])

theorem self_loop (ops : List Op) (p n : Nat) (z : Bool) (inside : p ≠ ops.length)
    (selfEdge : ops[p]? = some (.jump p)) : ∀ fuel, ¬ExitWithin ops fuel ⟨p,n,z⟩ := by
  intro fuel
  induction fuel with
  | zero => exact inside
  | succ k ih =>
    intro canExit
    cases canExit with
    | inl yes => exact inside yes
    | inr edge => exact ih (by simpa [step,selfEdge] using edge false)

end Norito.Native.ShaStream
