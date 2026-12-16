import RecordMemory

/-!
A layout fixes how much the function subtracts from the incoming stack
pointer. Only aligned, initialized slots have a physical interpretation.
The incoming stack argument lies just above the frame.
-/
namespace NiuePay.A64.FrameBytes
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure Valid (layout : Layout) (sp : Word) : Prop where
  room : layout.frameSize ≤ sp.toNat
  aligned : sp.toNat % 16 = 0

abbrev slot (layout : Layout) (k : Nat) := k < layout.frameSize ∧ k % 8 = 0

def addr (layout : Layout) (sp : Word) (k : Nat) := offset (frameArea layout sp).base k

variable {layout : Layout} {sp tp : Word} {k j i : Nat} {m n w : Memory} {s u : CPU} {ctx : Context}
  {base : Bases} {lengths : Lengths} {rows : List Row}

theorem slotAddress (valid : Valid layout sp) (hk : slot layout k) :
    (addr layout sp k).toNat = sp.toNat - layout.frameSize + k ∧ (addr layout sp k).toNat % 8 = 0 ∧
    ∀ i, i < 8 → (offset (addr layout sp k) i).toNat = sp.toNat - layout.frameSize + k + i ∧
      (frameArea layout sp).contains (offset (addr layout sp k) i) := by
  have endsp := frameExact (layout := layout) valid.room
  have baseEq : (frameArea layout sp).base.toNat + layout.frameSize = sp.toNat := endsp
  have alignment := valid.aligned
  have multiple : layout.frameSize % 16 = 0 := by cases layout <;> decide
  have fits := sp.isLt
  obtain ⟨lt, aligned⟩ := hk
  have position : (addr layout sp k).toNat = sp.toNat - layout.frameSize + k := by
    rw [addr, offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨position, by omega, ?_⟩
  intro i hi
  rw [Region.contains, endsp, offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A half-open byte interval relative to the adjusted stack pointer. -/
def Writes (layout : Layout) (sp : Word) (lo hi : Nat) (m n : Memory) :=
  ∀ p, n p ≠ m p → sp.toNat - layout.frameSize + lo ≤ p.toNat ∧ p.toNat < sp.toNat - layout.frameSize + hi

theorem Writes.refl {lo hi : Nat} (sp : Word) (m : Memory) : Writes layout sp lo hi m m :=
  fun _ ne => (ne rfl).elim

theorem Writes.trans {lo hi : Nat} (a : Writes layout sp lo hi m n) (b : Writes layout sp lo hi n w) :
    Writes layout sp lo hi m w := by
  intro p diff
  by_cases h : n p = m p
  · exact b p (fun eq => diff (eq.trans h))
  · exact a p h

theorem localWrites {lo hi : Nat} (update : Writes layout sp lo hi m n) (bound : hi ≤ layout.frameSize)
    (sep : Separation base lengths layout tp sp) :
    LocalWrites m n base lengths layout tp sp := by
  refine ⟨sep, ?_⟩
  intro p diff
  right
  have bounds := update p diff
  have eq := frameExact sep.frameFit
  have exactBase : (frameArea layout sp).base.toNat + layout.frameSize = sp.toNat := eq
  rw [Region.contains, eq]
  omega

/-- The separate frame and totals premise is essential. Separation alone
only keeps the columns apart from both mutable regions. -/
theorem preserveCaller {lo hi : Nat} {t : Totals}
    (update : Writes layout sp lo hi m n) (bound : hi ≤ layout.frameSize)
    (sep : Separation base lengths layout tp sp)
    (apart : (totalsArea tp).separate (frameArea layout sp))
    (backing : Backing m base lengths rows) (input : RecordMemory.Represents m tp t) :
    Backing n base lengths rows ∧ RecordMemory.Represents n tp t := by
  refine ⟨afterWrites backing (localWrites update bound sep), input.toValid, ?_⟩
  intro i lt
  rw [← input.bytes i lt]
  apply Classical.byContradiction
  intro diff
  have pos := input.toValid.address lt
  have bounds := update _ diff
  have eq : (frameArea layout sp).base.toNat + layout.frameSize = sp.toNat := frameExact sep.frameFit
  change tp.toNat + 96 ≤ (frameArea layout sp).base.toNat ∨
    (frameArea layout sp).base.toNat + layout.frameSize ≤ tp.toNat at apart
  omega

/-- Callee-saves stand for the actual twelve incoming register values.
The abstraction need not distinguish equal bit patterns in distinct registers.
Other opaque tags may be assigned arbitrary bits. -/
structure Values where
  incoming : Nat → Word
  other : Cell → Word

def bits (v : Values) : Cell → Word
  | .word x => x
  | .saved r => v.incoming r
  | cell => v.other cell

structure Represents (layout : Layout) (v : Values) (m : Memory) (sp : Word) (s : CPU) : Prop extends Valid layout sp where
  bytes : ∀ k, slot layout k → initialized (s.stack k) → ∀ i, i < 8 →
    m (offset (addr layout sp k) i) = some (lane (bits v (s.stack k)) i)

variable {v : Values} {x : Cell} {lo hi : Nat}

theorem Represents.wordAt (rep : Represents layout v m sp s) (hk : slot layout k)
    (ready : initialized (s.stack k)) :
    read64 m (addr layout sp k) = some (bits v (s.stack k)) :=
  littleEndian (rep.bytes k hk ready)

private theorem loadBytes (rep : Represents layout v m sp s) (width : s.layout.frameSize = layout.frameSize)
    (hk : slot layout k) (ok : load ctx s 31 k = some x) :
    read64 m (addr layout sp k) = some (bits v x) := by
  have lt := hk.1
  simp [load, guard, width, hk.2, Nat.le_of_lt lt, Nat.ne_of_lt lt] at ok
  split at ok
  · have ready : initialized (s.stack k) := by
      cases cell : s.stack k <;> simp [initialized] <;> simp [cell] at ok
    rw [rep.wordAt hk ready]
    cases cell : s.stack k <;> simp [cell] at ok <;> cases ok <;> rfl
  · cases ok

private theorem storeBytes (rep : Represents layout v m sp s) (hk : slot layout k)
    (left : lo ≤ k) (right : k + 8 ≤ hi)
    (ok : store s 31 k x = some u) :
    Represents layout v (write64 m (addr layout sp k) (bits v x)) sp u ∧
    Writes layout sp lo hi m (write64 m (addr layout sp k) (bits v x)) := by
  have position := (slotAddress rep.toValid hk).1
  constructor
  · have bank : u.stack = write s.stack k x := by
      simp [store, guard] at ok
      repeat' split at ok
      all_goals cases ok
      rfl
    refine ⟨rep.toValid, ?_⟩
    intro j hj ready i lt
    have bytePos := ((slotAddress rep.toValid hj).2.2 i lt).1
    rw [bank, write] at ready ⊢
    by_cases same : j = k
    · subst j
      rw [write64, if_pos (by omega), show (offset (addr layout sp k) i).toNat -
        (addr layout sp k).toNat = i by omega]
      simp
    · have aligned := hk.2
      have other := hj.2
      rw [write64, if_neg (by omega)]
      simpa [same] using rep.bytes j hj (by simpa [same] using ready) i lt
  · intro p changed
    unfold write64 at changed
    split at changed
    · omega
    · contradiction

/-- Single and paired transfers whose every byte lies in [lo,hi). -/
inductive Access (layout : Layout) (lo hi : Nat) : Instr → Prop where
  | one {read d k} : slot layout k → lo ≤ k → k + 8 ≤ hi → Access layout lo hi (.memory read d 31 k)
  | two {read d e k} : d ≠ e → slot layout k → slot layout (k+8) → lo ≤ k → k + 16 ≤ hi →
      Access layout lo hi (.pair read d e 31 k)

def effect (layout : Layout) (v : Values) (sp : Word) (m : Memory) (s u : CPU) : Instr → Option Memory
  | .memory false d 31 k => some (write64 m (addr layout sp k) (bits v (s.x d)))
  | .pair false d e 31 k => some (write64 (write64 m (addr layout sp k) (bits v (s.x d)))
      (addr layout sp (k+8)) (bits v (s.x e)))
  | .memory true d 31 k => do
      guard ((← read64 m (addr layout sp k)) == bits v (u.x d))
      return m
  | .pair true d e 31 k => do
      guard ((← read64 m (addr layout sp k)) == bits v (u.x d))
      guard ((← read64 m (addr layout sp (k+8))) == bits v (u.x e))
      return m
  | _ => none

/-- The physical read must return the bits of the register written by
transfer. Stores use its two original operands, even for a paired write. -/
theorem transferBytes (rep : Represents layout v m sp s) (width : s.layout.frameSize = layout.frameSize)
    {op : Instr} (access : Access layout lo hi op) (ok : transfer ctx s op = some u) :
    ∃ n, effect layout v sp m s u op = some n ∧ Represents layout v n sp u ∧
      Writes layout sp lo hi m n ∧ u.layout.frameSize = layout.frameSize := by
  cases access with
  | @one read d k hk low high =>
    cases read with
    | false =>
      have stored : store s 31 k (s.x d) = some u := ok
      obtain ⟨next, write⟩ := storeBytes rep hk low high stored
      refine ⟨_, rfl, next, write, ?_⟩
      simp [store, guard] at stored
      repeat' split at stored
      all_goals cases stored
      exact width
    | true =>
      change (load ctx s 31 k).bind (fun x => some (s.put d x)) = some u at ok
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at ok
      obtain ⟨x, read, rfl⟩ := ok
      refine ⟨m, ?_, ⟨rep.toValid, rep.bytes⟩, Writes.refl _ _, width⟩
      simp [effect, loadBytes rep width hk read, CPU.put, write, guard]
  | @two read d e k ne hk hj low high =>
    cases read with
    | false =>
      change (store s 31 k (s.x d)).bind (fun a => store a 31 (k+8) (s.x e)) = some u at ok
      rw [Option.bind_eq_some_iff] at ok
      obtain ⟨mid, first, second⟩ := ok
      obtain ⟨partialRep, partialWrite⟩ := storeBytes rep hk low (by omega : k+8 ≤ hi) first
      obtain ⟨next, finalWrite⟩ := storeBytes partialRep hj (by omega : lo ≤ k+8) high second
      refine ⟨_, rfl, next, partialWrite.trans finalWrite, ?_⟩
      simp [store, guard] at first second
      repeat' split at first
      all_goals cases first
      repeat' split at second
      all_goals cases second
      exact width
    | true =>
      change (load ctx s 31 k).bind (fun x => (load ctx s 31 (k+8)).bind
        (fun y => some ((s.put d x).put e y))) = some u at ok
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at ok
      obtain ⟨x, a, y, b, rfl⟩ := ok
      refine ⟨m, ?_, ⟨rep.toValid, rep.bytes⟩, Writes.refl _ _, width⟩
      simp [effect, loadBytes rep width hk a, loadBytes rep width hj b, CPU.put, write, guard, ne]

def block (ctx : Context) : List (Nat × Instr) → CPU → Option CPU
  | [], s => some s
  | (_,op) :: rest, s => do block ctx rest (← transfer ctx s op)

def checked (layout : Layout) (ctx : Context) (v : Values) (sp : Word) :
    List (Nat × Instr) → CPU → Memory → Option (CPU × Memory)
  | [], s, m => some (s,m)
  | (_,op) :: rest, s, m => do
    let u ← transfer ctx s op
    checked layout ctx v sp rest u (← effect layout v sp m s u op)

theorem blockBytes (rep : Represents layout v m sp s) (width : s.layout.frameSize = layout.frameSize)
    {ops : List (Nat × Instr)} (area : ∀ inst ∈ ops, Access layout lo hi inst.2)
    (ok : block ctx ops s = some u) :
    ∃ n, checked layout ctx v sp ops s m = some (u,n) ∧ Represents layout v n sp u ∧
      Writes layout sp lo hi m n := by
  induction ops generalizing s m with
  | nil =>
    cases ok
    exact ⟨m, rfl, rep, Writes.refl _ _⟩
  | cons inst rest ih =>
    obtain ⟨pc,op⟩ := inst
    simp only [block, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, a, b⟩ := ok
    obtain ⟨next, did, coherent, change, width'⟩ :=
      transferBytes rep width (area (pc,op) List.mem_cons_self) a
    obtain ⟨last, step, result, tail⟩ :=
      ih coherent width' (fun i h => area i (List.mem_cons_of_mem _ h)) b
    exact ⟨last, by simp [checked, a, did, step], result, change.trans tail⟩

/-- All twelve incoming words are still present after any changes to
the spill area. Scratch registers may all be clobbered. -/
theorem retains (rep : Represents layout v m sp s)
    (above : ∀ k, slot layout k → initialized (s.stack k) → hi ≤ k)
    (change : Writes layout sp 0 hi m n) (scratch : Bank) :
    Represents layout v n sp {s with x := scratch} := by
  refine ⟨rep.toValid, ?_⟩
  intro k hk ready i lt
  change n _ = some (lane (bits v (s.stack k)) i)
  rw [← rep.bytes k hk ready i lt]
  apply Classical.byContradiction
  intro ne
  have bound := change _ ne
  have high := above k hk ready
  have pos := ((slotAddress rep.toValid hk).2.2 i lt).1
  omega

theorem unchanged {ops : List (Nat × Instr)}
    (loads : ∀ inst ∈ ops, ∃ d e k, inst.2 = Instr.pair true d e 31 k)
    (ok : checked layout ctx v sp ops s m = some (u,n)) : n = m := by
  induction ops generalizing s m with
  | nil =>
    cases ok
    rfl
  | cons pc rest ih =>
    obtain ⟨i,op⟩ := pc
    obtain ⟨d,e,k,eq⟩ := loads (i,op) List.mem_cons_self
    change op = _ at eq
    subst op
    simp only [checked, effect, bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨mid, _, next, ⟨_, _, _, _, _, _, _, _, eq⟩, more⟩ := ok
    cases eq
    exact ih (fun j h => loads j (List.mem_cons_of_mem _ h)) more

end NiuePay.A64.FrameBytes
