namespace Norito.Release.ArrayReadProgress

structure Arm where
  indices : List Nat
  destination : Option Nat
  cost : Nat

def span (a n : Nat) := (List.range n).map (a+·)

-- Word indices are relative to the linked entry. A terminal row includes RET.
def arms (mode : CopyBranch) : List Arm := [
  ⟨span 0 10 ++ [22,23], none, 12⟩,
  ⟨span 0 15 ++ [73], none, 16⟩,
  ⟨span 0 22, none, 22⟩,
  ⟨span 0 19 ++ span 24 5, some 57, 24⟩,
  ⟨span 0 19 ++ span 24 7, some 57, 26⟩,
  ⟨span 0 19 ++ span 24 12, some 36, 31⟩,
  ⟨span 36 3, some 45, 3⟩,
  ⟨span 45 4 ++ span 39 6, some 52, 10⟩,
  ⟨span 45 4 ++ span 39 6, some 45, 10⟩,
  ⟨span 45 7 ++ span 39 6, some 52, 13⟩,
  ⟨span 45 7 ++ span 39 6, some 45, 13⟩,
  ⟨[52,53,19,20,21], none, 5⟩,
  ⟨span 52 5, some 36, 5⟩, ⟨span 52 5, some 57, 5⟩,
  ⟨[57,74,75], none, 3⟩, ⟨span 57 5, some 67, 5⟩,
  ⟨[67,68], some 69, 2⟩,
  ⟨[69], some (if mode = .self then 69 else 62), 1⟩,
  ⟨span 69 4, some 62, 4⟩,
  ⟨span 62 5 ++ [73], none, 6⟩, ⟨span 62 5, some 67, 5⟩]

def signedField (w bits : Nat) : Int := if w < 2^(bits-1) then w else (w : Int) - 2^bits

def successor (pc w : Nat) (q : Option Nat) : Bool :=
  if w = 0xd65f03c0 then q.isNone
  else match q with
  | none => false
  | some to_ =>
    if w >>> 26 = 5 then (to_ : Int) == (pc : Int) + signedField (w%2^26) 26
    else if w &&& 0xff000010 = 0x54000000 || w &&& 0x7e000000 = 0x34000000 then
      to_ == pc+1 || (to_ : Int) == (pc : Int) + signedField ((w >>> 5)%2^19) 19
    else to_ == pc+1

def follows (ws : Array Nat) (last : Option Nat) : List Nat → Bool
  | [] => true
  | p::tail => (ws[p]?.map (fun w => successor p w (tail.head? <|> last))).getD false && follows ws last tail

def qualified (ws : Array Nat) (mode : CopyBranch) := (arms mode).all fun a =>
  !a.indices.isEmpty && a.indices.length == a.cost && follows ws a.destination a.indices

def State.pc : State → Nat
  | .entry => 0 | .beginHeader _ => 36 | .headerByte .. => 45 | .compareHeader .. => 52
  | .beginCopy => 57 | .checkCopy .. => 67 | .branchCopy .. => 69 | .copyByte .. => 62

def Move.dest : Move → Option Nat | .returned .. => none | .next _ t => some t.pc

def Move.cost : Move → Nat | .returned k _ | .next k _ => k

-- Every semantic step selects a native path with the same start, destination
-- and cost. The linked decoder below also checks every edge of every such arm.
def certified (p : CopyBranch) (s : State) (m : Move) :=
  (arms p).any fun a => a.indices.head? == some s.pc && a.destination == m.dest && a.cost == m.cost

theorem stepCertified (p : CopyBranch) (a : Args) (s : State) : certified p s (step p a s) = true := by
  cases s <;> cases p <;> simp only [step]
  all_goals repeat' split
  all_goals first | rfl | contradiction | simp_all

theorem headerAddressInRange {pos j stride len : Nat} (start : 2 ≤ j) (top : j ≤ stride)
    (room : pos+stride ≤ len) (word : len < modulus) :
    headerAddress pos j = pos+j-2 ∧ headerAddress pos j < len := by
  have at_ : pos+j+modulus-2 = pos+j-2+modulus := by omega
  have bounded : pos+j-2 < modulus := by omega
  simp [headerAddress, at_, Nat.mod_eq_of_lt bounded]
  omega

theorem copyAddressInRange (a : Args) (i : Nat) (live : i < a.count.toNat)
    (fits : finish a ≤ a.length.toNat) :
    let offset := a.start.toNat + i*a.layout.stride + a.layout.stride - 1
    offset < a.length.toNat ∧ offset % modulus = offset := by
  have nonzero : 0 < a.layout.stride := by cases a.layout <;> decide
  have room := Nat.mul_le_mul_right a.layout.stride (Nat.succ_le_of_lt live)
  rw [Nat.succ_mul] at room
  have word := a.length.isLt
  unfold finish at fits
  dsimp
  constructor
  · omega
  · apply Nat.mod_eq_of_lt; unfold modulus; omega

-- The original conditional is taken on the first byte of this native Dense
-- example. Replacing only its immediate can leave PC and NZCV unchanged forever.
def witness : Args := ⟨.dense,0,1,1,1,fun _ => 0⟩

theorem reachesMutation : step .self witness .entry = .next 24 .beginCopy ∧
    step .self witness .beginCopy = .next 5 (.checkCopy 0 1) ∧
    step .self witness (.checkCopy 0 1) = .next 2 (.branchCopy 0 1) ∧
    step .self witness (.branchCopy 0 1) = .next 1 (.branchCopy 0 1) := by decide +kernel

theorem mutationNeverReturns {n v} : ¬Runs .self witness (.branchCopy 0 1) n v := by
  intro r
  generalize hs : State.branchCopy 0 1 = s at r
  induction r with
  | ret h => cases hs; rw [reachesMutation.2.2.2] at h; contradiction
  | more h _ ih =>
    cases hs; rw [reachesMutation.2.2.2] at h
    injection h with _ same
    exact ih same

end Norito.Release.ArrayReadProgress
