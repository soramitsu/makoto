import ControlBounds

namespace Norito.Release.BulkProgress
open Norito.Native.Flow Norito.Release.Bounds

abbrev Wd := BitVec 64
abbrev Regs := Nat → Wd
structure State where
  x : Regs
  z : Bool
def put (s : State) (d : Nat) (v : Wd) : State :=
  {s with x := fun r => if r = d then v else s.x r}

inductive Insn where
  | noop | havoc (d : Nat) | postLoad (d base : Nat)
  | mov (d n : Nat) | lsr (d n k : Nat) | inc (d n : Nat) | subsOne (d n : Nat)
  | cmp (n m : Nat) | jump (dst : Nat) | cb (r : Nat) (zero : Bool) (dst : Nat)
  | cond (cc dst : Nat)
  deriving DecidableEq, Repr

-- For a rank proof, an arbitrary result overapproximates the values of loads,
-- address arithmetic and byte calculations. Preserve the actual destinations.
def decodeLoop (pc w : Nat) : Option Insn := do
  let d := w%32
  let n := bits w 5 5
  let m := bits w 16 5
  if w >>> 26 == 5 then return .jump (← target pc (bits w 0 26) 26)
  if w &&& 0xfe000000 == 0xb4000000 then
    return .cb d (bits w 24 1 == 0) (← target pc (bits w 5 19) 19)
  if w &&& 0xff000010 == 0x54000000 then
    guard ([0,1,3].contains (w%16))
    return .cond (w%16) (← target pc (bits w 5 19) 19)
  if w &&& 0xffc0fc00 == 0xd340fc00 then return .lsr d n (bits w 16 6)
  if w &&& 0xffe0ffe0 == 0xaa0003e0 then return .mov d m
  if w &&& 0xfffffc00 == 0x91000400 then return .inc d n
  if w &&& 0xfffffc00 == 0xf1000400 then return .subsOne d n
  if w &&& 0xffe0fc1f == 0xeb00001f then return .cmp n m
  if w &&& 0xffe0fc00 == 0x38206800 then return .noop -- STRB (register offset)
  if w &&& 0xfffffc00 == 0x38401400 then return .postLoad d n
  if w &&& 0xfffffc00 == 0x32190000 || [0x9ac00800,0x9bc07c00,0xcb004000,0x8b000000,0x38606800].contains
      (w &&& 0xffe0fc00) || w &&& 0xffe08000 == 0x9b008000 ||
      w &&& 0xffe00c00 == 0x9a800000 then return .havoc d
  none

def applyInsn (i : Insn) (pc : Nat) (pick : Nat → Bool) (noise : Nat → Nat → Wd) (s : State) : Nat × State :=
  let next := pc+4
  match i with
  | .noop => (next,s)
  | .havoc d => (next,put s d (noise pc d))
  | .postLoad d n => (next,put (put s n (s.x n+1)) d (noise pc d))
  | .mov d n => (next,put s d (s.x n))
  | .lsr d n k => (next,put s d (s.x n >>> k))
  | .inc d n => (next,put s d (s.x n+1))
  | .subsOne d n =>
    let y := s.x n-1
    (next,{put s d y with z := decide (y=0)})
  | .cmp n m => (next,{s with z := decide (s.x n = s.x m)})
  | .jump dst => (dst,s)
  | .cb r zero dst => (if decide (s.x r = 0) == zero then dst else next,s)
  | .cond cc dst =>
    let taken := if cc = 0 then s.z else if cc = 1 then !s.z else pick pc
    (if taken then dst else next,s)

-- One trip from the only loop entry back to it or out of the region.
-- Bind each node and both actual successors to the decoded linked instruction.
inductive Tree where
  | leaf (pc : Nat)
  | linear (pc : Nat) (i : Insn) (next : Tree)
  | branch (pc : Nat) (i : Insn) (no yes : Tree)
  deriving Repr

def Tree.pc : Tree → Nat | .leaf p | .linear p .. | .branch p .. => p
def Insn.linear : Insn → Nat → Option Nat
  | .jump d, _ => some d
  | .cb .., _ | .cond .., _ => none
  | _, p => some (p+4)

def Tree.valid (read : Nat → Option Insn) (head exit : Nat) : Tree → Bool
  | .leaf p => p == head || p == exit
  | .linear p i t =>
    let next := i.linear p
    read p == some i && next == some t.pc && t.valid read head exit
  | .branch p i no yes =>
    let taken := match i with | .cb _ _ d | .cond _ d => some d | _ => none
    read p == some i && no.pc == p+4 && taken == some yes.pc &&
      no.valid read head exit && yes.valid read head exit

def Tree.run (sel : Nat → Bool) (fresh : Nat → Nat → Wd) (s : State) : Tree → Nat × State
  | .leaf p => (p,s)
  | .linear p i t => t.run sel fresh (applyInsn i p sel fresh s).2
  | .branch p i no yes =>
    let (q,state) := applyInsn i p sel fresh s
    if q = p+4 then no.run sel fresh state else yes.run sel fresh state

def Tree.depth : Tree → Nat
  | .leaf _ => 0
  | .linear _ _ t => 1+t.depth
  | .branch _ _ l r => 1+max l.depth r.depth

def positiveDistance (v : Wd) := if v = 0 then 2^64 else v.toNat

theorem shiftReduces (x : Wd) (h : x >>> 14 ≠ 0) : (x >>> 7).toNat < x.toNat := by
  have gt : 0 < x.toNat := by
    by_cases eq : x = 0
    · simp [eq] at h
    · bv_omega
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem downReduces (x : Wd) (h : x-1 ≠ 0) : positiveDistance (x-1) < positiveDistance x := by
  unfold positiveDistance
  rw [if_neg h]
  split
  · exact BitVec.isLt _
  · rename_i nz
    have pos : 1 ≤ x := by bv_omega
    rw [BitVec.toNat_sub_of_le pos]
    have p : 0 < x.toNat := by bv_omega
    simp; omega

theorem upReduces (lim x : Wd) (h : lim ≠ x+1) :
    positiveDistance (lim-(x+1)) < positiveDistance (lim-x) := by
  have a : lim-(x+1) = (lim-x)-1 := by bv_omega
  rw [a]; apply downReduces; bv_omega

abbrev Descent (t : Tree) (head exit : Nat) (rank : State → Nat) :=
  ∀ s sel fresh, let (p,u) := t.run sel fresh s
                 p = exit ∨ (p = head ∧ rank u < rank s)

-- Every series of register values, memory loads and branch outcomes leaves the
-- loop within rank+1 rounds, each bounded by the deepest decoded tree path.
def Returns (t : Tree) (head exit : Nat) : Nat → State → Prop
  | 0, _ => False
  | k+1, s => ∀ sel fresh, let (p,u) := t.run sel fresh s
                          p = exit ∨ (p = head ∧ Returns t head exit k u)

theorem bounded (t : Tree) (head exit : Nat) (rank : State → Nat) (h : Descent t head exit rank) (k : Nat) :
    ∀ s, rank s < k → Returns t head exit k s := by
  induction k with
  | zero => simp
  | succ n ih =>
    intro s credit sel fresh
    obtain done | ⟨again,less⟩ := h s sel fresh
    · exact .inl done
    · exact .inr ⟨again,ih _ (by omega)⟩

inductive Trace (read : Nat → Option Insn) (sel : Nat → Bool) (fresh : Nat → Nat → Wd) :
    Nat → State → Nat → Nat → State → Prop where
  | halt (p s) : Trace read sel fresh p s 0 p s
  | step {p s i n q u} (h : read p = some i)
      (tail : Trace read sel fresh (applyInsn i p sel fresh s).1 (applyInsn i p sel fresh s).2 n q u) :
        Trace read sel fresh p s (n+1) q u

theorem linearPC (i : Insn) {p q : Nat} (h : i.linear p = some q) (sel fresh s) :
    (applyInsn i p sel fresh s).1 = q := by
  cases i <;> simp_all [Insn.linear,applyInsn]

theorem branchPC (i : Insn) {p jump : Nat}
    (h : (match i with | .cb _ _ d | .cond _ d => some d | _ => none) = some jump)
    (sel fresh s) : (applyInsn i p sel fresh s).1 = p+4 ∨ (applyInsn i p sel fresh s).1 = jump := by
  cases i <;> simp_all [applyInsn] <;> grind

theorem decodedTrip (t : Tree) (read : Nat → Option Insn) (head exit : Nat)
    (ok : t.valid read head exit = true) (sel fresh s) :
    ∃ n, n ≤ t.depth ∧ Trace read sel fresh t.pc s n (t.run sel fresh s).1 (t.run sel fresh s).2 := by
  induction t generalizing s with
  | leaf p => exact ⟨0,Nat.zero_le _,Trace.halt _ _⟩
  | linear p i t ih =>
    simp only [Tree.valid,Bool.and_eq_true,beq_iff_eq] at ok
    have dest := linearPC i (p:=p) (q:=t.pc) ok.1.2 sel fresh s
    obtain ⟨n,c,trace⟩ := ih ok.2 (applyInsn i p sel fresh s).2
    simp only [Tree.pc,Tree.run,Tree.depth]
    exact ⟨n+1,by omega,.step ok.1.1 (by simpa only [dest] using trace)⟩
  | branch p i no yes left right =>
    simp only [Tree.valid,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨word,fall⟩,jump⟩,lo⟩,hi⟩ := ok
    have dst := branchPC i (p:=p) jump sel fresh s
    by_cases taken : (applyInsn i p sel fresh s).1 = p+4
    · obtain ⟨n,c,trace⟩ := left lo (applyInsn i p sel fresh s).2
      simp only [Tree.run,if_pos taken,Tree.pc,Tree.depth]
      exact ⟨n+1,by omega,.step word (by simpa only [taken,←fall] using trace)⟩
    · obtain ⟨n,c,trace⟩ := right hi (applyInsn i p sel fresh s).2
      simp only [Tree.run,if_neg taken,Tree.pc,Tree.depth]
      exact ⟨n+1,by omega,.step word (by simpa only [dst.resolve_left taken] using trace)⟩

-- A certified phase consists of decoded instructions, a finite concrete trip
-- on each round, and a universal bound on the number of rounds.
def Region (read : Nat → Option Insn) (head exit cost : Nat) : Prop :=
  ∃ (tree : Tree) (rounds : Nat), tree.pc = head ∧ tree.valid read head exit = true ∧
    (∀ s, Returns tree head exit rounds s) ∧ rounds*tree.depth ≤ cost ∧
    (∀ s sel fresh, ∃ n, n ≤ tree.depth ∧ Trace read sel fresh head s n
      (tree.run sel fresh s).1 (tree.run sel fresh s).2)

inductive Event where | op (t : Transfer) | region (dst : Nat)
  deriving DecidableEq

inductive Ends (atPC : Nat → Option Event) (read : Nat → Option Insn) : Nat → Nat → Prop where
  | ret {p} (eq : atPC p = some (.op .ret)) : Ends atPC read p 1
  | go {p q n} (eq : atPC p = some (.op (.go q))) (tail : Ends atPC read q n) : Ends atPC read p (1+n)
  | choose {p a b l r} (eq : atPC p = some (.op (.choose a b)))
      (left : Ends atPC read a l) (right : Ends atPC read b r) : Ends atPC read p (1+max l r)
  | region {p q cost n} (eq : atPC p = some (.region q))
      (body : Region read p q cost) (tail : Ends atPC read q n) : Ends atPC read p (cost+n)
end Norito.Release.BulkProgress
