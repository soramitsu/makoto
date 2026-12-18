import LocalCMoveSites
import LocalCTestSafety

/-!
Program evaluations of both sets of arguments before transfer_copy.
Each address in the prefix denotes one eight-byte lvalue conversion.
All call argument permutations and the relative orders inside the
subscripts, subtraction and size test are independent. Address-taking
and sizeof never read an entry from the backing array.
-/
namespace NativeProof.LocalCMoveArgs
open LocalCFrame (Memory Visible Agree Action Effect window plan)
open LocalCEvaluation (Tree Eval Event)
open LocalCTest (Read Twin Permutation Order bytes word loadWord scalar scalar_kept two three)
open LocalCMoveSites (entry count copyWidth)

structure Args where
  dst : Nat
  src : Nat
  width : Nat
  overlap : Bool
  deriving DecidableEq

structure ShiftSlots where
  v0 : Nat
  index : Nat

structure GrowthSlots where
  q : Nat
  p : Nat
  old : Nat
  fresh : Nat

def shiftArgs (base : Nat) (len pos : UInt64) : Args :=
  ⟨entry base pos, entry base (pos+1), count len pos, true⟩

def growthArgs (d s : Nat) (oldSize newSize : UInt64) : Args :=
  ⟨d, s, copyWidth oldSize newSize, false⟩

-- *v0 is the descriptor at the address held in the v0 slot.
-- ptr occupies offset 0 and len occupies offset 8. In &ptr[i],
-- reading ptr is mandatory even when the move has width zero.
def address (o : Permutation) (x : ShiftSlots) (next : Bool) :=
  two o (scalar .program (.field x.v0 0 8)) (loadWord .program x.index 8) fun base i =>
    let pos := UInt64.ofNat i
    .done (entry base (if next then pos + 1 else pos))

def width (o : Permutation) (x : ShiftSlots) :=
  two o (scalar .program (.field x.v0 8 8)) (loadWord .program x.index 8) fun len i =>
    .done (count (UInt64.ofNat len) (UInt64.ofNat i))

def shift (o : Order) (x : ShiftSlots) : Read Args :=
  three (o 0) (address (o 1) x false) (address (o 2) x true) (width (o 3) x)
    fun d s n => .done ⟨d,s,n,true⟩

-- The conditional expression loads the selected size again. Equality
-- goes to the new_size arm. The other arm is not evaluated.
def choose (o : Permutation) (x : GrowthSlots) :=
  two o (loadWord .program x.old 8) (loadWord .program x.fresh 8) fun a b =>
    loadWord .program (if a < b then x.old else x.fresh) 8

def growth (o : Order) (x : GrowthSlots) : Read Args :=
  three (o 0) (loadWord .program x.q 8) (loadWord .program x.p 8) (choose (o 1) x)
    fun d s n => .done ⟨d,s,n,false⟩

variable {v : Visible} {m : Memory}

private theorem wordTwin (p : Nat) : Twin v (loadWord .program p 8) (loadWord .program p 8) :=
  scalar_kept (.load p 8)

theorem shiftTwin (o : Order) (x : ShiftSlots) : Twin v (shift o x) (shift o x) := by
  have addressEq : ∀ j next, Twin v (address (o j) x next) (address (o j) x next) := by
    intro j next
    apply Twin.two (o j) (scalar_kept (.field x.v0 0 8)) (wordTwin _)
    rintro _ _ _ _ rfl rfl
    exact Twin.ret rfl
  have widthEq : Twin v (width (o 3) x) (width (o 3) x) := by
    apply Twin.two (o 3) (scalar_kept (.field x.v0 8 8)) (wordTwin _)
    rintro _ _ _ _ rfl rfl
    exact Twin.ret rfl
  apply Twin.three (o 0) (addressEq 1 false) (addressEq 2 true) widthEq
  rintro _ _ _ _ _ _ rfl rfl rfl
  exact Twin.ret rfl

theorem growthTwin (o : Order) (x : GrowthSlots) : Twin v (growth o x) (growth o x) := by
  have chooseEq : Twin v (choose (o 1) x) (choose (o 1) x) := by
    apply Twin.two (o 1) (wordTwin x.old) (wordTwin x.fresh)
    rintro _ _ _ _ rfl rfl
    exact wordTwin _
  apply Twin.three (o 0) (wordTwin x.q) (wordTwin x.p) chooseEq
  rintro _ _ _ _ _ _ rfl rfl rfl
  exact Twin.ret rfl

def loads (m : Memory) (ps : List Nat) : List Event :=
  ps.map fun p => .access (.load p 8) (plan (.load p 8) (window m ⟨p,8⟩))

-- The continuation runs in exactly the same state as the call operands.
-- Even the read values in the program trace use the reference memory m.
def Emits {α : Type} (v : Visible) (m : Memory) (r : Read α) (x : α) (ps : List Nat) : Prop :=
  ∀ ⦃β : Type⦄ ⦃t p f y u g es⦄ (k : α → Tree β),
    Agree v m t → Eval p (k x) t f y u g es →
    Eval p (r.emit v k) t f y u g (loads m ps ++ es)

variable {α β γ δ : Type} {a : Read α} {b : Read β} {c : Read γ}
    {x : α} {y : β} {z : γ} {w : δ} {as bs cs ds : List Nat}

theorem Emits.ret (x : α) : Emits v m (.done x) x [] := by
  intro _ _ _ _ _ _ _ _ k _ rest
  exact rest

theorem Emits.seq {next : α → Read β} (hx : Emits v m a x as) (hy : Emits v m (next x) y bs) :
    Emits v m (a.seq next) y (as ++ bs) := by
  intro _ _ _ _ _ _ _ _ k eq rest
  rw [Read.emit_seq]
  simpa only [loads, List.map_append, List.append_assoc] using
    hx (fun i => (next i).emit v k) eq (hy k eq rest)

theorem Emits.wordLoad {p value : Nat} (got : word v m p 8 = some value) :
    Emits v m (loadWord .program p 8) value [p] := by
  intro _ t policy f y u g es k eq rest
  unfold word bytes at got
  split at got
  · rename_i success
    obtain ⟨visible, live⟩ := Bool.and_eq_true_iff.mp success
    simp only [Option.map_some, Option.some.injEq] at got
    subst value
    let a := Action.load p 8
    let e := plan a (window m ⟨p,8⟩)
    have ok : LocalCFrame.permit v .program a = true := Bool.and_eq_true_iff.mpr ⟨visible,rfl⟩
    have step : LocalCFrame.evaluate t a = some e := by
      rw [← (LocalCFrame.program_step eq ok).1]
      simp [a, e, LocalCFrame.evaluate, LocalCFrame.source, LocalCFrame.legal, plan, live,
        LocalCFrame.target]
      simp [window]
    have same : LocalCFrame.install t a e = t := by
      funext i
      simp [LocalCFrame.install, LocalCFrame.target, LocalCFrame.inside, a]
    simp only [loadWord, LocalCTest.fetch, Read.seq, Read.emit, visible, ↓reduceIte]
    apply Eval.access step
    rw [same]
    exact rest
  · contradiction

def pair (o : Permutation) (as bs : List Nat) := if o.reverse then bs ++ as else as ++ bs

def triple (o : Permutation) (as bs cs : List Nat) :=
  match o.first3.val with
  | 0 => as ++ pair o bs cs
  | 1 => bs ++ pair o as cs
  | _ => cs ++ pair o as bs

theorem Emits.pairOf (o : Permutation) {k : α → β → Read γ}
    (hx : Emits v m a x as) (hy : Emits v m b y bs) (hz : Emits v m (k x y) z cs) :
    Emits v m (two o a b k) z (pair o as bs ++ cs) := by
  unfold two pair
  split
  · rw [List.append_assoc]
    exact hy.seq (hx.seq hz)
  · rw [List.append_assoc]
    exact hx.seq (hy.seq hz)

theorem Emits.tripleOf (o : Permutation) {k : α → β → γ → Read δ}
    (hx : Emits v m a x as) (hy : Emits v m b y bs) (hz : Emits v m c z cs)
    (hw : Emits v m (k x y z) w ds) :
    Emits v m (three o a b c k) w (triple o as bs cs ++ ds) := by
  unfold three triple
  generalize o.first3.val = first
  match first with
  | 0 =>
    rw [List.append_assoc]
    exact hx.seq (Emits.pairOf o hy hz hw)
  | 1 =>
    rw [List.append_assoc]
    exact hy.seq (Emits.pairOf o hx hz hw)
  | _ + 2 =>
    change Emits v m _ w ((cs ++ pair o as bs) ++ ds)
    rw [List.append_assoc]
    exact hz.seq (Emits.pairOf o hx hy hw)

def shiftLoads (o : Order) (x : ShiftSlots) (header : Nat) :=
  triple (o 0) (pair (o 1) [x.v0,header] [x.index]) (pair (o 2) [x.v0,header] [x.index])
    (pair (o 3) [x.v0,header+8] [x.index])

def growthLoads (o : Order) (x : GrowthSlots) (oldSize newSize : UInt64) :=
  triple (o 0) [x.q] [x.p]
    (pair (o 1) [x.old] [x.fresh] ++ [if oldSize < newSize then x.old else x.fresh])

theorem loadCounts (o : Order) (x : ShiftSlots) (header : Nat)
    (y : GrowthSlots) (oldSize newSize : UInt64) :
    (shiftLoads o x header).length = 9 ∧ (growthLoads o y oldSize newSize).length = 5 := by
  have two : ∀ (i : Permutation) a b, (pair i a b).length = a.length + b.length := by
    intro i a b
    unfold pair
    split <;> simp [Nat.add_comm]
  have three : ∀ (i : Permutation) a b c,
      (triple i a b c).length = a.length + b.length + c.length := by
    intro i a b c
    unfold triple
    split <;> rw [List.length_append, two] <;> omega
  simp [shiftLoads, growthLoads, two, three]

theorem shiftEval {x : ShiftSlots} {header base : Nat} {len pos : UInt64} (o : Order)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some len.toNat) (index : word v m x.index 8 = some pos.toNat) :
    Emits v m (shift o x) (shiftArgs base len pos) (shiftLoads o x header) := by
  have ptrLoad : Emits v m (scalar .program (.field x.v0 0 8)) base [x.v0,header] :=
    Emits.seq (Emits.wordLoad ptr) (Emits.wordLoad data)
  have lenLoad : Emits v m (scalar .program (.field x.v0 8 8)) len.toNat [x.v0,header+8] :=
    Emits.seq (Emits.wordLoad ptr) (Emits.wordLoad length)
  have addr : ∀ j next, Emits v m (address (o j) x next)
      (entry base (if next then pos + 1 else pos)) (pair (o j) [x.v0,header] [x.index]) := by
    intro j next
    unfold address
    rw [← List.append_nil (pair _ _ _)]
    apply Emits.pairOf (o j) ptrLoad (Emits.wordLoad index)
    simp only [UInt64.ofNat_toNat]
    exact Emits.ret _
  have size : Emits v m (width (o 3) x) (count len pos) (pair (o 3) [x.v0,header+8] [x.index]) := by
    unfold width
    rw [← List.append_nil (pair _ _ _)]
    apply Emits.pairOf (o 3) lenLoad (Emits.wordLoad index)
    simp only [UInt64.ofNat_toNat]
    exact Emits.ret _
  unfold shift shiftLoads
  rw [← List.append_nil (triple _ _ _ _)]
  exact Emits.tripleOf (o 0) (addr 1 false) (addr 2 true) size (Emits.ret _)

theorem growthEval {x : GrowthSlots} {d s : Nat} {oldSize newSize : UInt64} (o : Order)
    (dest : word v m x.q 8 = some d) (src : word v m x.p 8 = some s)
    (old : word v m x.old 8 = some oldSize.toNat) (fresh : word v m x.fresh 8 = some newSize.toNat) :
    Emits v m (growth o x) (growthArgs d s oldSize newSize) (growthLoads o x oldSize newSize) := by
  have width : Emits v m (choose (o 1) x) (copyWidth oldSize newSize)
      (pair (o 1) [x.old] [x.fresh] ++ [if oldSize < newSize then x.old else x.fresh]) := by
    unfold choose
    apply Emits.pairOf (o 1) (Emits.wordLoad old) (Emits.wordLoad fresh)
    simp only [← UInt64.lt_iff_toNat_lt]
    unfold copyWidth
    split
    · exact Emits.wordLoad old
    · exact Emits.wordLoad fresh
  unfold growth growthLoads
  rw [← List.append_nil (triple _ _ _ _)]
  exact Emits.tripleOf (o 0) (Emits.wordLoad dest) (Emits.wordLoad src) width (Emits.ret _)

run_cmd do
  checkNativeProofAxioms ``shiftTwin
  checkNativeProofAxioms ``growthTwin
  checkNativeProofAxioms ``Emits.ret
  checkNativeProofAxioms ``Emits.seq
  checkNativeProofAxioms ``Emits.wordLoad
  checkNativeProofAxioms ``Emits.pairOf
  checkNativeProofAxioms ``Emits.tripleOf
  checkNativeProofAxioms ``loadCounts
  checkNativeProofAxioms ``shiftEval
  checkNativeProofAxioms ``growthEval

end NativeProof.LocalCMoveArgs
