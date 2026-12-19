import RetailPrefixes

/-! A single execution of the retail chain. The runtime bridge must supply
one trajectory of full machine states, the entry image, the observations
at the recorded offsets, and coverage of memory changes by its write log.
Successive steps use the entire predecessor state, even when two distinct
states could share the same visible registers and memory. There is no
requirement that such states have interchangeable successors. -/
namespace NiuePay.ContinuousRetail
open SegmentReplay (Addr Machine View run runAdd)
open SegmentRetail (Bytes duration offset onStack onResult point)
open RetailColumns (Boundary Input Joined atStep enter leave start)
open RetailPrefixes (Agrees Sums)
open RetailResult (opening result)
open Batch (Row)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem offsets : offset 0 = 0 ∧ offset 32 = 20069945 ∧ offset 33 = 20069979 ∧
    (∀ i : Fin 34, offset i ≤ offset 33) := by decide

theorem advance (i : Nat) : offset (i+1) = offset i + duration i := by
  simp only [offset, List.range_succ, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

variable {S : Type} {m : Machine S} {s : S} {states other : Nat → S}

/-- A successful uninterrupted run. The time index counts completed
instructions. In particular a checkpoint never installs its recorded view. -/
structure Trace (m : Machine S) (s : S) (states : Nat → S) : Prop where
  initial : states 0 = s
  allowed : ∀ j, j ≤ offset 33 → m.allowed (states j)
  step : ∀ j, j < offset 33 → m.step (states j) = some (states (j+1))

theorem through (trace : Trace m s states) {n : Nat} (hn : n ≤ offset 33) :
    run m n s = some (states n) := by
  induction n with
  | zero => rw [trace.initial]; rfl
  | succ j ih =>
    rw [runAdd, ih (by omega), Option.bind_some, run, trace.step j hn]
    rfl

/-- Determinism fixes even omitted fields throughout a given execution.
The premise is equality of the entire initial state. -/
theorem unique (t : Trace m s states) (u : Trace m s other)
    {j : Nat} (hj : j ≤ offset 33) : states j = other j :=
  Option.some.inj ((through t hj).symm.trans (through u hj))

/-- A proposed replacement at any time has to agree on the complete
state to be a checkpoint of this execution. -/
theorem rejectReset (trace : Trace m s states) {j : Nat} (hj : j ≤ offset 33)
    {replacement : S} (changed : replacement ≠ states j) :
    run m j s ≠ some replacement := by
  intro h
  exact changed (Option.some.inj (h.symm.trans (through trace hj)))

theorem consecutive (trace : Trace m s states) {i : Nat} (hi : i < 33) :
    run m (duration i) (states (offset i)) = some (states (offset (i+1))) := by
  have stop := through trace (offsets.2.2.2 ⟨i+1,by omega⟩)
  change run m (offset (i+1)) s = _ at stop
  rw [advance, runAdd, through trace (offsets.2.2.2 ⟨i,by omega⟩), Option.bind_some] at stop
  rw [advance]
  exact stop

/-- A monitored byte write at step j occurs between states j and j+1.
The bridge must account for every changed byte, including changes undone
before the next checkpoint. -/
structure Writes (m : Machine S) (states : Nat → S) (store : Nat → Addr → Prop) : Prop where
  covers : ∀ j, j < offset 33 → ∀ a,
    (m.view (states (j+1))).mem a ≠ (m.view (states j)).mem a → store j a
  permitted : ∀ j, j < offset 33 → ∀ a, store j a →
    onStack a ∨ (offset 32 ≤ j ∧ onResult a)

variable {store : Nat → Addr → Prop} {fixed : Bytes}

/-- Frame preservation at every instruction. Previously invisible changes
to a column followed by restoring writes would violate the write premise. -/
theorem preserved (trace : Trace m s states) (log : Writes m states store)
    {n : Nat} (hn : n ≤ offset 33) (a : Addr) (off : ¬onStack a)
    (stable : n ≤ offset 32 ∨ ¬onResult a) :
    (m.view (states n)).mem a = (m.view s).mem a := by
  induction n with
  | zero => rw [trace.initial]
  | succ j ih =>
    have same : (m.view (states (j+1))).mem a = (m.view (states j)).mem a := by
      apply Classical.byContradiction
      intro changed
      obtain stack | ⟨late,out⟩ := log.permitted j hn a (log.covers j hn a changed)
      · exact off stack
      · rcases stable with early | outside
        · omega
        · exact outside out
    exact same.trans (ih (by omega) (stable.imp_left (fun h => Nat.le_of_succ_le h)))

theorem unpublished (trace : Trace m s states) (log : Writes m states store)
    {n : Nat} (hn : n ≤ 20069945) (a : Addr) (hit : onResult a) :
    (m.view (states n)).mem a = (m.view s).mem a := by
  have off : ¬ onStack a := by unfold onStack; unfold onResult at hit; omega
  exact preserved trace log (by rw [offsets.2.2.1]; omega) a off
    (.inl (by rw [offsets.2.1]; exact hn))

variable {rs : List Row}

theorem inputs (trace : Trace m s states) (log : Writes m states store)
    (img : Input (m.view s).mem rs) {n : Nat} (hn : n ≤ offset 33) :
    Input (m.view (states n)).mem rs := by
  have safe (a : Addr) (bound : a.toNat < 0x30ffff000 ∨
      (0x310000000 ≤ a.toNat ∧ a.toNat < 0x330000fa0)) :
      (m.view (states n)).mem a = (m.view s).mem a :=
    preserved trace log hn a (by unfold onStack; omega) (.inr (by unfold onResult; omega))
  have word {p : Nat} {v : Addr} (bound : 0x310000000 ≤ p ∧ p+8 ≤ 0x330000fa0)
      (bytes : BlockedColumns.stored (m.view s).mem p v) :
      BlockedColumns.stored (m.view (states n)).mem p v := by
    intro i hi
    rw [safe _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    exact bytes i hi
  refine ⟨img.size, ?_, ?_, ?_⟩
  · exact word (by decide) img.capture
  · intro c hc
    obtain ⟨cap,ptr,len⟩ := img.header c hc
    exact ⟨word (by omega) cap, word (by omega) ptr, word (by omega) len⟩
  · intro c hc j hj i hi
    have range := RetailColumns.region hc hj hi
    rw [safe _ (by rw [range.2.2.2]; omega)]
    exact img.columns c hc j hj i hi

/-- Only register projections and the two mutable objects need to be
compared at a checkpoint. Read-only bytes come from the original entry. -/
structure Snapshot (actual saved : View) : Prop where
  pc : actual.pc = saved.pc
  sp : actual.sp = saved.sp
  flags : actual.nzcv = saved.nzcv
  general : actual.x = saved.x
  simd : actual.q = saved.q
  buffers : ∀ a, onStack a ∨ onResult a → actual.mem a = saved.mem a

def Observed (m : Machine S) (states : Nat → S) (fixed : Bytes) : Prop :=
  ∀ i, i ≤ 33 → Snapshot (m.view (states (offset i))) (point fixed i)

private theorem complete {actual saved : View} (snap : Snapshot actual saved)
    (rest : ∀ a, ¬ onStack a → ¬ onResult a → actual.mem a = saved.mem a) :
    actual = saved := by
  have bytes : actual.mem = saved.mem := by
    funext a
    by_cases stack : onStack a
    · exact snap.buffers a (.inl stack)
    by_cases result : onResult a
    · exact snap.buffers a (.inr result)
    exact rest a stack result
  obtain ⟨pc,sp,flags,gprs,q,_⟩ := snap
  cases actual
  cases saved
  simp only [View.mk.injEq]
  exact ⟨pc,sp,flags,gprs,q,bytes⟩

theorem checkpoint (trace : Trace m s states) (log : Writes m states store)
    (entry : m.view s = point fixed 0) (seen : Observed m states fixed)
    {i : Nat} (hi : i ≤ 33) : m.view (states (offset i)) = point fixed i := by
  apply complete (seen i hi)
  intro a off outside
  rw [preserved trace log (offsets.2.2.2 ⟨i,Nat.lt_succ_of_le hi⟩) a off (.inr outside), entry]
  change SegmentRetail.memory fixed _ _ = SegmentRetail.memory fixed _ _
  simp only [SegmentRetail.memory, if_neg off, if_neg outside]

private theorem atOffset (trace : Trace m s states) {i : Nat} (hi : i ≤ 33) :
    run m (offset i) s = some (atStep m s (offset i)) ∧
    atStep m s (offset i) = states (offset i) := by
  have hit : run m (offset i) s = some (states (offset i)) :=
    through trace (offsets.2.2.2 ⟨i,Nat.lt_succ_of_le hi⟩)
  rw [atStep, hit]
  exact ⟨rfl,rfl⟩

theorem reached (trace : Trace m s states) (log : Writes m states store)
    (entry : m.view s = point fixed 0) (seen : Observed m states fixed)
    {k : Nat} (hk : k < 16) : Boundary m s fixed k := by
  have hi : start k < 33 := by unfold start; omega
  have arrival := atOffset trace (Nat.le_of_lt hi)
  have departure := atOffset trace (show start k + 1 ≤ 33 from hi)
  have before : m.view (atStep m s (enter k)) = point fixed (start k) := by
    rw [enter, arrival.2, checkpoint trace log entry seen (Nat.le_of_lt hi)]
  have exitTime : leave k = offset (start k + 1) := (advance _).symm
  have after : m.view (atStep m s (leave k)) = point fixed (start k + 1) := by
    rw [exitTime, departure.2, checkpoint trace log entry seen (show start k + 1 ≤ 33 from hi)]
  obtain ⟨_,arg,link,_,_,_,sp,count,code⟩ := RetailColumns.checkpoints ⟨k,hk⟩
  refine ⟨arrival.1,?_,before,after,?_,?_,?_,?_,?_⟩
  · rw [exitTime]; exact departure.1
  · rw [before]; exact arg
  · rw [before]; exact link
  · rw [after]; exact sp
  · rw [after]; exact count
  · rw [after]; exact code

theorem joined (img : Input (m.view s).mem rs) (good : ∀ r ∈ rs, r.valid)
    (sums : Sums rs) (entry : m.view s = point fixed 0)
    (trace : Trace m s states) (log : Writes m states store) (seen : Observed m states fixed) :
    Joined m s fixed rs := by
  have total := sums 16 (by decide)
  rw [List.take_of_length_le (by rw [img.size]; decide), RetailPrefixes.endpoints.2.2] at total
  have checked := RetailResult.source img.size good total
  have visits : ∀ k, k < 16 → Boundary m s fixed k :=
    fun _ hk => reached trace log entry seen hk
  have supplied := RetailColumns.chain img entry visits
  have ⟨reads,driver,_⟩ := BlockedColumns.million opening supplied
  have ⟨first,last⟩ := RetailColumns.ledgers fixed checked
  have initial : RetailColumns.readLedger (RetailColumns.frames m s 0).mem = some opening := by
    rw [RetailColumns.frames,(visits 0 (by decide)).before]
    exact first
  refine ⟨?_,visits,reads,initial,?_,checked,?_⟩
  · rw [entry] at img ⊢
    exact RetailColumns.header img
  · rw [RetailColumns.replay,initial,Option.bind_some]
    exact driver
  · rw [(visits 15 (by decide)).after]
    exact last

/-- Same source, prefix, execution and publication conclusions as the
segmented theorem. Admissibility and the write log concern this single
trajectory. No transfer between machine states sharing a view is used. -/
theorem retail (img : Input (m.view s).mem rs) (good : ∀ r ∈ rs, r.valid)
    (sums : Sums rs) (entry : m.view s = point fixed 0)
    (trace : Trace m s states) (log : Writes m states store) (seen : Observed m states fixed) :
    Joined m s fixed rs ∧
    (∀ k, k < 16 → ∃ xs ys rest,
      BlockedChain.partition rs = xs ++ ys :: rest ∧ xs.length = k ∧ Agrees m s xs ys) ∧
    (m.view s).pc = 0x100177628 ∧
    ∃ t, run m 20069979 s = some t ∧ m.allowed t ∧
      m.view t = point fixed 33 ∧ (m.view t).pc = 0x340000000 ∧
      (m.view t).sp = 0x30ffff5b0 ∧
      (∀ a, onResult a → (m.view t).mem a = some (RetailResult.byteAt
        (BlockedChain.publish (result rs).outcome.totals) (a.toNat-0x330000fa0))) ∧
      ∀ a, ¬onStack a → ¬onResult a → (m.view t).mem a = (m.view s).mem a := by
  have ok := joined img good sums entry trace log seen
  have last := checkpoint trace log entry seen (Nat.le_refl 33)
  have top := Nat.le_refl (offset 33)
  refine ⟨ok, RetailPrefixes.every img.size sums ok, ?_, states (offset 33), ?_,
    trace.allowed _ top, last, ?_, ?_, ?_, ?_⟩
  · rw [entry]; rfl
  · rw [← offsets.2.2.1]; exact through trace top
  · rw [last]; rfl
  · rw [last]; rfl
  · intro a hit
    have bound : a.toNat-0x330000fa0 < 96 := by unfold onResult at hit; omega
    rw [last, SegmentRetail.published fixed a hit, ok.source.physical,
      RetailResult.encoding.2.2 ⟨_,bound⟩]
  · intro a off outside
    exact preserved trace log top a off (.inr outside)

#print axioms offsets
#print axioms advance
#print axioms through
#print axioms unique
#print axioms rejectReset
#print axioms consecutive
#print axioms preserved
#print axioms unpublished
#print axioms inputs
#print axioms checkpoint
#print axioms reached
#print axioms joined
#print axioms retail
end NiuePay.ContinuousRetail
