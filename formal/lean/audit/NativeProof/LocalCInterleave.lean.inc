import LocalCTransferPlan

/-!
Interleaving of unsequenced argument reads. Each occurrence has its own
label, even for repeated and aliased lvalues. A legal schedule visits all
labels exactly once, with a pointer conversion before its field load and
both sides of the size comparison before the chosen arm. No adjacency
or whole-argument ordering is imposed. The ordinary nonvolatile C slots
are stable until argument evaluation completes. Both trees run the same
schedule and compute addresses from the answers to their own earlier reads.
-/
namespace NativeProof.LocalCInterleave
open LocalCFrame (Memory Visible Agree)
open LocalCEvaluation (Policy Files matchesFiles)
open LocalCMoveArgs (Args Emits ShiftSlots GrowthSlots shiftArgs growthArgs)
open LocalCMoveSites (entry count copyWidth)
open LocalCTransferLog (Clock ValidClock)
open LocalCTransferCall (PreservedAt)
open LocalCTest (Read Twin word loadWord scalar_kept)

variable {α : Type} [DecidableEq α] {v : Visible} {m t : Memory} {f g : Files} {c : Clock}

-- The prefix is recorded in reverse. Membership is all that is needed.
def ordered (needs : α → List α) : List α → List α → Bool
  | _, [] => true
  | seen, i :: rest => (needs i).all (fun j => seen.contains j) && ordered needs (i::seen) rest

def legal (labels : List α) (needs : α → List α) (order : List α) :=
  order.isPerm labels && ordered needs [] order

abbrev Values (ι : Type) := ι → Nat
abbrev Address (ι : Type) := ι → Values ι → Nat

def put (w : Values α) (i : α) (n : Nat) : Values α :=
  fun j => if j = i then n else w j

def run (addr : Address α) (finish : Values α → Args) :
    List α → Values α → Read Args
  | [], w => .done (finish w)
  | i :: rest, w =>
    (loadWord .program (addr i w) 8).seq fun n => run addr finish rest (put w i n)

def start (addr : Address α) (finish : Values α → Args) (order : List α) :=
  run addr finish order (fun _ => 0)

def addresses (addr : Address α) (values : Values α) (order : List α) :=
  order.map fun i => addr i values

theorem twin (addr : Address α) (finish : Values α → Args) (order : List α) (w : Values α) :
    Twin v (run addr finish order w) (run addr finish order w) := by
  induction order generalizing w with
  | nil => exact Twin.ret rfl
  | cons i rest ih =>
    rw [run]
    exact (scalar_kept (.load (addr i w) 8)).same fun n => ih (put w i n)

theorem operands {values : Values α} {addr : Address α} {labels order : List α}
    {needs : α → List α} (finish : Values α → Args)
    (total : ∀ i, i ∈ labels) (allowed : legal labels needs order = true)
    (stable : ∀ i w, (∀ j ∈ needs i, w j = values j) → addr i w = addr i values)
    (read : ∀ i, word v m (addr i values) 8 = some (values i)) :
    Emits v m (start addr finish order) (finish values) (addresses addr values order) := by
  have aux : ∀ xs prev w, ordered needs prev xs = true →
      (∀ i, i ∈ prev ∨ i ∈ xs) → (∀ i ∈ prev, w i = values i) →
      Emits v m (run addr finish xs w) (finish values) (addresses addr values xs) := by
    intro xs
    induction xs with
    | nil =>
      intro prev w _ complete known
      have eq : w = values := funext fun i => known i ((complete i).resolve_right (List.not_mem_nil))
      rw [eq]
      exact Emits.ret _
    | cons i xs ih =>
      intro prev w ok complete known
      obtain ⟨ready,tail⟩ := Bool.and_eq_true_iff.mp ok
      have same := stable i w (fun j h => known j (List.contains_iff_mem.mp
        (List.all_eq_true.mp ready j h)))
      rw [run, same]
      change Emits v m _ (finish values) ([addr i values] ++ addresses addr values xs)
      apply Emits.seq (Emits.wordLoad (read i))
      apply ih _ _ tail
      · intro j
        rcases complete j with seen | future
        · exact .inl (List.mem_cons_of_mem _ seen)
        rcases List.mem_cons.mp future with rfl | later
        · exact .inl (List.mem_cons_self)
        · exact .inr later
      · intro j seen
        by_cases eq : j = i
        · simp [put,eq]
        · rw [put, if_neg eq]
          exact known j ((List.mem_cons.mp seen).resolve_left eq)
  obtain ⟨permutation,valid⟩ := Bool.and_eq_true_iff.mp allowed
  exact aux order [] _ valid
    (fun i => .inr ((List.isPerm_iff.mp permutation).mem_iff.mpr (total i))) (by simp)

inductive Shift where
  | dstV | dstPtr | dstAt
  | srcV | srcPtr | srcAt
  | lenV | len | lenAt
  deriving DecidableEq

def shiftLabels : List Shift :=
  [.dstV,.dstPtr,.dstAt,.srcV,.srcPtr,.srcAt,.lenV,.len,.lenAt]

def shiftNeeds : Shift → List Shift
  | .dstPtr => [.dstV]
  | .srcPtr => [.srcV]
  | .len => [.lenV]
  | _ => []

def shiftAddr (x : ShiftSlots) : Address Shift
  | .dstV | .srcV | .lenV => fun _ => x.v0
  | .dstPtr => fun w => w .dstV
  | .srcPtr => fun w => w .srcV
  | .len => fun w => w .lenV + 8
  | .dstAt | .srcAt | .lenAt => fun _ => x.index

def shiftResult (w : Values Shift) : Args :=
  ⟨entry (w .dstPtr) (UInt64.ofNat (w .dstAt)),
   entry (w .srcPtr) (UInt64.ofNat (w .srcAt) + 1),
   count (UInt64.ofNat (w .len)) (UInt64.ofNat (w .lenAt)), true⟩

def shiftValues (header base : Nat) (len pos : UInt64) : Values Shift
  | .dstV | .srcV | .lenV => header
  | .dstPtr | .srcPtr => base
  | .len => len.toNat
  | .dstAt | .srcAt | .lenAt => pos.toNat

inductive Grow where
  | dst | src | old | fresh | selected
  deriving DecidableEq

def growthLabels : List Grow := [.dst,.src,.old,.fresh,.selected]

def growthNeeds : Grow → List Grow
  | .selected => [.old,.fresh]
  | _ => []

def growthAddr (x : GrowthSlots) : Address Grow
  | .dst => fun _ => x.q
  | .src => fun _ => x.p
  | .old => fun _ => x.old
  | .fresh => fun _ => x.fresh
  | .selected => fun w => if w .old < w .fresh then x.old else x.fresh

def growthResult (w : Values Grow) : Args := ⟨w .dst, w .src, w .selected, false⟩

def growthValues (d s : Nat) (oldSize newSize : UInt64) : Values Grow
  | .dst => d
  | .src => s
  | .old => oldSize.toNat
  | .fresh => newSize.toNat
  | .selected => copyWidth oldSize newSize

theorem shiftEval {x : ShiftSlots} {header base : Nat} {len pos : UInt64} {order : List Shift}
    (allowed : legal shiftLabels shiftNeeds order = true)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some len.toNat) (index : word v m x.index 8 = some pos.toNat) :
    Emits v m (start (shiftAddr x) shiftResult order) (shiftArgs base len pos)
      (addresses (shiftAddr x) (shiftValues header base len pos) order) := by
  have result : shiftArgs base len pos = shiftResult (shiftValues header base len pos) := by
    simp [shiftArgs, shiftResult, shiftValues]
  rw [result]
  apply operands _ _ allowed
  · intro i w prior
    cases i <;> try rfl
    · exact prior .dstV (by decide)
    · exact prior .srcV (by decide)
    · exact congrArg (· + 8) (prior .lenV (by decide))
  · intro i
    cases i <;> first | exact ptr | exact data | exact length | exact index
  · intro i
    cases i <;> decide

theorem growthEval {x : GrowthSlots} {d s : Nat} {oldSize newSize : UInt64} {order : List Grow}
    (allowed : legal growthLabels growthNeeds order = true)
    (dest : word v m x.q 8 = some d) (src : word v m x.p 8 = some s)
    (old : word v m x.old 8 = some oldSize.toNat) (fresh : word v m x.fresh 8 = some newSize.toNat) :
    Emits v m (start (growthAddr x) growthResult order) (growthArgs d s oldSize newSize)
      (addresses (growthAddr x) (growthValues d s oldSize newSize) order) := by
  apply operands (values := growthValues d s oldSize newSize) growthResult _ allowed
  · intro i w prior
    cases i <;> try rfl
    simp only [growthAddr, prior .old (by decide), prior .fresh (by decide)]
  · intro i
    cases i <;> try first | exact dest | exact src | exact old | exact fresh
    simp only [growthAddr, growthValues, copyWidth, ← UInt64.lt_iff_toNat_lt]
    split
    · exact old
    · exact fresh
  · intro i
    cases i <;> decide

-- One proof for the two concrete transfer primitives. Only address
-- dependencies restrict the order. All loaded values come from m.
theorem paired {addr : Address α} {finish : Values α → Args} {order : List α}
    {q : Args} {ps : List Nat} {site : LocalCGrammar.Site}
    (p : Policy) (clock : ValidClock c) (mem : Agree v m t) (io : matchesFiles f g)
    (code : LocalCTransferCall.site q = site)
    (values : Emits v m (start addr finish order) q ps)
    (valid : LocalCMove.Valid v m q.dst q.src q.width q.overlap) :
    PreservedAt p v m t f g c site (start addr finish order) q ps := by
  subst site
  exact ⟨rfl, LocalCTransferCall.wrapper c valid,
    LocalCMoveCall.call mem io (twin _ _ _ _) values valid
      (LocalCTransferCall.privateCalls v c) (LocalCTransferCall.safe p clock valid)⟩

theorem shift {x : ShiftSlots} {header base : Nat} {len cap pos : UInt64} {order : List Shift}
    (p : Policy) (clock : ValidClock c) (mem : Agree v m t) (io : matchesFiles f g)
    (allowed : legal shiftLabels shiftNeeds order = true)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some len.toNat) (index : word v m x.index 8 = some pos.toNat)
    (a : LocalCMoveSites.Allocation v m base (cap.toNat*48))
    (items : LocalCMove.Readable m base (len.toNat*48)) (hit : pos < len)
    (room : len ≤ cap) (limit : cap ≤ 8) :
    PreservedAt p v m t f g c .shift (start (shiftAddr x) shiftResult order)
      (shiftArgs base len pos) (addresses (shiftAddr x) (shiftValues header base len pos) order) :=
  paired p clock mem io rfl (shiftEval allowed ptr data length index)
    (LocalCMoveSites.shift a items hit room limit)

theorem growth {x : GrowthSlots} {d s : Nat} {oldSize newSize : UInt64} {order : List Grow}
    (p : Policy) (clock : ValidClock c) (mem : Agree v m t) (io : matchesFiles f g)
    (allowed : legal growthLabels growthNeeds order = true)
    (dest : word v m x.q 8 = some d) (src : word v m x.p 8 = some s)
    (old : word v m x.old 8 = some oldSize.toNat) (fresh : word v m x.fresh 8 = some newSize.toNat)
    {prior : Memory} (nonempty : 0 < oldSize.toNat)
    (a : LocalCMoveSites.Allocation v prior s oldSize.toNat)
    (items : LocalCMove.Readable prior s oldSize.toNat)
    (grant : LocalCCalloc.Grant v prior d newSize.toNat) (limit : newSize ≤ 384)
    (priorBytes : ∀ i, i < oldSize.toNat → m (s+i) = prior (s+i))
    (newBytes : ∀ i, i < newSize.toNat → m (d+i) = LocalCCalloc.granted prior d newSize.toNat (d+i)) :
    PreservedAt p v m t f g c .growth (start (growthAddr x) growthResult order)
      (growthArgs d s oldSize newSize) (addresses (growthAddr x) (growthValues d s oldSize newSize) order) := by
  apply paired p clock mem io rfl (growthEval allowed dest src old fresh)
  have valid := LocalCCalloc.growth nonempty a items grant limit
  obtain ⟨lhs,rhs⟩ := LocalCMoveSites.widthBounds oldSize newSize
  refine {valid with input := ?_, output := ?_}
  · intro i hi
    have inside := Nat.lt_of_lt_of_le hi lhs
    change ∃ b, m (s+i) = .byte b
    rw [priorBytes i inside]
    exact items i inside
  · intro i hi
    change m (d+i) ≠ .freed
    rw [newBytes i (Nat.lt_of_lt_of_le hi rhs)]
    exact valid.output i hi

open LocalCTransferPlan (Call calls coverage)
open LocalCGrowRequest (oldSize newSize Storage)

theorem plannedShift {a : Call} {x : ShiftSlots} {header base : Nat} {order : List Shift}
    (p : Policy) (mem : Agree v m t) (io : matchesFiles f g)
    (seen : a ∈ calls) (kind : a.op.kind = 4) (allowed : legal shiftLabels shiftNeeds order = true)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some a.edit.len) (index : word v m x.index 8 = a.hit)
    (allocated : LocalCMoveSites.Allocation v m base (a.edit.cap*48))
    (items : LocalCMove.Readable m base (a.edit.len*48)) :
    PreservedAt p v m t f g a.clock .shift (start (shiftAddr x) shiftResult order)
      (shiftArgs base a.len a.pos) (addresses (shiftAddr x) (shiftValues header base a.len a.pos) order) := by
  have ok := List.all_eq_true.mp coverage.2.2.2.1 a seen
  unfold Call.erase at ok
  obtain ⟨_,matchAt,hit,room,small,len,cap,_⟩ := (of_decide_eq_true ok) kind
  rw [matchAt] at index
  rw [← len] at length items
  rw [← cap] at allocated
  exact shift p (LocalCTransferPlan.clock seen) mem io allowed ptr data length index
    allocated items hit room small

theorem plannedGrowth {a : Call} {x : GrowthSlots} {s d : Nat} {order : List Grow} {prior : Memory}
    (p : Policy) (mem : Agree v m t) (io : matchesFiles f g)
    (seen : a ∈ calls) (kind : a.op.kind = 0) (allowed : legal growthLabels growthNeeds order = true)
    (objects : Storage v m prior x s d a.edit.len a.edit.cap) :
    PreservedAt p v m t f g a.clock .growth (start (growthAddr x) growthResult order)
      (growthArgs d s (oldSize a.edit.cap) (newSize a.edit.cap))
      (addresses (growthAddr x) (growthValues d s (oldSize a.edit.cap) (newSize a.edit.cap)) order) := by
  have ok := List.all_eq_true.mp coverage.2.2.1 a seen
  unfold Call.copy at ok
  obtain ⟨_,_,full,live,small,_⟩ := (of_decide_eq_true ok) kind
  obtain ⟨_,old,fresh,_,limit⟩ := LocalCGrowRequest.selected s d full live small
  exact growth p (LocalCTransferPlan.clock seen) mem io allowed objects.dest objects.src
    objects.old objects.fresh (by rw [old,full]; omega)
    (by rw [old,full]; exact objects.allocated) (by rw [old]; exact objects.items)
    (by rw [fresh]; exact objects.grant) limit (by rw [old,full]; exact objects.priorBytes)
    (by rw [fresh]; exact objects.newBytes)

private def crossShift : List Shift :=
  [.dstV,.lenV,.srcAt,.srcV,.dstAt,.len,.srcPtr,.lenAt,.dstPtr]

private def crossGrowth : List Grow := [.fresh,.dst,.old,.src,.selected]

-- Both cross-argument schedules are admitted. A premature field read,
-- early selection, omitted occurrence or repeated label is rejected.
theorem controls :
    legal shiftLabels shiftNeeds crossShift = true ∧
    addresses (shiftAddr ⟨1,9⟩) (shiftValues 32 64 4 1) crossShift = [1,1,9,1,9,40,32,9,32] ∧
    legal shiftLabels shiftNeeds (crossShift.reverse) = false ∧
    legal shiftLabels shiftNeeds (crossShift.dropLast) = false ∧
    legal shiftLabels shiftNeeds (crossShift ++ [.len]) = false ∧
    legal growthLabels growthNeeds crossGrowth = true ∧
    addresses (growthAddr ⟨1,9,17,25⟩) (growthValues 32 64 4 8) crossGrowth = [25,1,17,9,17] ∧
    addresses (growthAddr ⟨1,9,17,25⟩) (growthValues 32 64 4 4) crossGrowth = [25,1,17,9,25] ∧
    legal growthLabels growthNeeds [.fresh,.dst,.selected,.src,.old] = false ∧
    legal growthLabels growthNeeds [.old,.selected,.fresh,.dst,.src] = false := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``twin
  checkNativeProofAxioms ``operands
  checkNativeProofAxioms ``shiftEval
  checkNativeProofAxioms ``growthEval
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``shift
  checkNativeProofAxioms ``growth
  checkNativeProofAxioms ``plannedShift
  checkNativeProofAxioms ``plannedGrowth
  checkNativeProofAxioms ``controls

end NativeProof.LocalCInterleave
