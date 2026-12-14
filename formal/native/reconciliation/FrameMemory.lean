import RoomIteration
import RecordMemory

/-!
Byte interpretation of the capacity kernel's private stack. The incoming SP
is the upper bound, so the eighth argument at incoming SP is outside this
frame. Offsets 0 and 8 hold live low limbs. Offsets 16 through 104 retain
the twelve incoming register values. Only a tagged, initialized slot may
be loaded. Unused bytes can contain arbitrary data.
-/
namespace NiuePay.A64.Room.FrameMemory
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Fail closed even when an undecodable word is unrelated to SP. -/
def sites : Nat → List Nat → Option (List (Nat × Instr))
  | _, [] => some []
  | pc, word :: words => do
    let op ← decodeRoom pc word
    let rest ← sites (pc+1) words
    match op with
    | .base inst =>
      match inst with
      | .enter | .leave | .enter128 | .leave128
      | .memory _ _ 31 _ | .pair _ _ _ 31 _ => return (pc,inst) :: rest
      | _ => return rest
    | _ => return rest

def saves : List (Nat × Instr) := [
  (1,.pair false 28 27 31 16), (2,.pair false 26 25 31 32),
  (3,.pair false 24 23 31 48), (4,.pair false 22 21 31 64),
  (5,.pair false 20 19 31 80), (6,.pair false 29 30 31 96)]

def spills : List (Nat × Instr) := [
  (51,.memory false 17 31 8), (111,.memory true 17 31 8),
  (113,.memory false 17 31 8), (122,.memory false 12 31 0),
  (185,.memory true 16 31 0), (190,.memory true 16 31 8),
  (196,.pair false 26 17 31 0), (271,.memory true 12 31 0),
  (277,.memory true 9 31 8)]

def restores : List (Nat × Instr) := [
  (280,.pair true 29 30 31 96), (281,.pair true 20 19 31 80),
  (282,.pair true 22 21 31 64), (283,.pair true 24 23 31 48),
  (284,.pair true 26 25 31 32), (285,.pair true 28 27 31 16)]

def expected : List (Nat × Instr) :=
  [(0,.enter)] ++ saves ++ [(31,.memory true 10 31 112)] ++
    spills ++ restores ++ [(286,.leave)]

theorem linkedSlots : sites 0 image = some expected := by rfl

structure Valid (sp : Word) : Prop where
  room : 112 ≤ sp.toNat
  aligned : sp.toNat % 16 = 0

abbrev slot (k : Nat) := k < 112 ∧ k % 8 = 0

def addr (sp : Word) (k : Nat) := offset (frameArea .pay sp).base k

variable {sp tp : Word} {k j i : Nat} {m n w : Memory} {s u : CPU} {ctx : Context}
  {base : Bases} {lengths : Lengths} {rows : List Row}

theorem slotAddress (valid : Valid sp) (hk : slot k) :
    (addr sp k).toNat = sp.toNat - 112 + k ∧ (addr sp k).toNat % 8 = 0 ∧
    ∀ i, i < 8 → (offset (addr sp k) i).toNat = sp.toNat - 112 + k + i ∧
      (frameArea .pay sp).contains (offset (addr sp k) i) := by
  have endsp := frameExact (layout := .pay) valid.room
  have baseEq : (frameArea .pay sp).base.toNat + 112 = sp.toNat := endsp
  have alignment := valid.aligned
  have fits := sp.isLt
  obtain ⟨lt, aligned⟩ := hk
  have position : (addr sp k).toNat = sp.toNat - 112 + k := by
    rw [addr, offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨position, by omega, ?_⟩
  intro i hi
  rw [Region.contains, endsp, offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- A half-open byte interval relative to the adjusted stack pointer. -/
def Writes (sp : Word) (lo hi : Nat) (m n : Memory) :=
  ∀ p, n p ≠ m p → sp.toNat - 112 + lo ≤ p.toNat ∧ p.toNat < sp.toNat - 112 + hi

theorem Writes.refl {lo hi : Nat} (sp : Word) (m : Memory) : Writes sp lo hi m m :=
  fun _ ne => (ne rfl).elim

theorem Writes.trans {lo hi : Nat} (a : Writes sp lo hi m n) (b : Writes sp lo hi n w) :
    Writes sp lo hi m w := by
  intro p diff
  by_cases h : n p = m p
  · exact b p (fun eq => diff (eq.trans h))
  · exact a p h

theorem localWrites {lo hi : Nat} (update : Writes sp lo hi m n) (bound : hi ≤ 112)
    (sep : Separation base lengths .pay tp sp) :
    LocalWrites m n base lengths .pay tp sp := by
  refine ⟨sep, ?_⟩
  intro p diff
  right
  have bounds := update p diff
  have eq := frameExact sep.frameFit
  have exactBase : (frameArea .pay sp).base.toNat + 112 = sp.toNat := eq
  rw [Region.contains, eq]
  omega

/-- The separate frame and totals premise is essential. Separation alone
only keeps the columns apart from both mutable regions. -/
theorem preserveCaller {lo hi : Nat} {t : Totals}
    (update : Writes sp lo hi m n) (bound : hi ≤ 112)
    (sep : Separation base lengths .pay tp sp)
    (apart : (totalsArea tp).separate (frameArea .pay sp))
    (backing : Backing m base lengths rows) (input : RecordMemory.Represents m tp t) :
    Backing n base lengths rows ∧ RecordMemory.Represents n tp t := by
  refine ⟨afterWrites backing (localWrites update bound sep), input.toValid, ?_⟩
  intro i lt
  rw [← input.bytes i lt]
  apply Classical.byContradiction
  intro diff
  have pos := input.toValid.address lt
  have bounds := update _ diff
  have eq : (frameArea .pay sp).base.toNat + 112 = sp.toNat := frameExact sep.frameFit
  change tp.toNat + 96 ≤ (frameArea .pay sp).base.toNat ∨
    (frameArea .pay sp).base.toNat + 112 ≤ tp.toNat at apart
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

structure Represents (v : Values) (m : Memory) (sp : Word) (s : CPU) : Prop extends Valid sp where
  bytes : ∀ k, slot k → initialized (s.stack k) → ∀ i, i < 8 →
    m (offset (addr sp k) i) = some (lane (bits v (s.stack k)) i)

variable {v : Values} {x : Cell} {lo hi : Nat}

theorem Represents.wordAt (rep : Represents v m sp s) (hk : slot k)
    (ready : initialized (s.stack k)) :
    read64 m (addr sp k) = some (bits v (s.stack k)) :=
  littleEndian (rep.bytes k hk ready)

private theorem loadBytes (rep : Represents v m sp s) (width : s.layout.frameSize = 112)
    (hk : slot k) (ok : load ctx s 31 k = some x) :
    read64 m (addr sp k) = some (bits v x) := by
  have lt := hk.1
  simp [load, guard, width, hk.2, Nat.le_of_lt lt, Nat.ne_of_lt lt] at ok
  split at ok
  · have ready : initialized (s.stack k) := by
      cases cell : s.stack k <;> simp [initialized] <;> simp [cell] at ok
    rw [rep.wordAt hk ready]
    cases cell : s.stack k <;> simp [cell] at ok <;> cases ok <;> rfl
  · cases ok

private theorem storeBytes (rep : Represents v m sp s) (hk : slot k)
    (left : lo ≤ k) (right : k + 8 ≤ hi)
    (ok : store s 31 k x = some u) :
    Represents v (write64 m (addr sp k) (bits v x)) sp u ∧
    Writes sp lo hi m (write64 m (addr sp k) (bits v x)) := by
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
      rw [write64, if_pos (by omega), show (offset (addr sp k) i).toNat -
        (addr sp k).toNat = i by omega]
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
inductive Access (lo hi : Nat) : Instr → Prop where
  | one {read d k} : slot k → lo ≤ k → k + 8 ≤ hi → Access lo hi (.memory read d 31 k)
  | two {read d e k} : d ≠ e → slot k → slot (k+8) → lo ≤ k → k + 16 ≤ hi →
      Access lo hi (.pair read d e 31 k)

def effect (v : Values) (sp : Word) (m : Memory) (s u : CPU) : Instr → Option Memory
  | .memory false d 31 k => some (write64 m (addr sp k) (bits v (s.x d)))
  | .pair false d e 31 k => some (write64 (write64 m (addr sp k) (bits v (s.x d)))
      (addr sp (k+8)) (bits v (s.x e)))
  | .memory true d 31 k => do
      guard ((← read64 m (addr sp k)) == bits v (u.x d))
      return m
  | .pair true d e 31 k => do
      guard ((← read64 m (addr sp k)) == bits v (u.x d))
      guard ((← read64 m (addr sp (k+8))) == bits v (u.x e))
      return m
  | _ => none

/-- The physical read must return the bits of the register written by
transfer. Stores use its two original operands, even for a paired write. -/
theorem transferBytes (rep : Represents v m sp s) (width : s.layout.frameSize = 112)
    {op : Instr} (access : Access lo hi op) (ok : transfer ctx s op = some u) :
    ∃ n, effect v sp m s u op = some n ∧ Represents v n sp u ∧
      Writes sp lo hi m n ∧ u.layout.frameSize = 112 := by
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

/-- Entire spill access domain of the decoded image. Neither lane of
the paired write at 196 may overlap the first save at offset 16. -/
theorem spillDomain : ∀ inst ∈ spills, Access 0 16 inst.2 := by
  simp only [spills, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro
                | exact .one (by decide) (by decide) (by decide)
                | exact .two (by decide) (by decide) (by decide) (by decide) (by decide)

def block (ctx : Context) : List (Nat × Instr) → CPU → Option CPU
  | [], s => some s
  | (_,op) :: rest, s => do block ctx rest (← transfer ctx s op)

def checked (ctx : Context) (v : Values) (sp : Word) :
    List (Nat × Instr) → CPU → Memory → Option (CPU × Memory)
  | [], s, m => some (s,m)
  | (_,op) :: rest, s, m => do
    let u ← transfer ctx s op
    checked ctx v sp rest u (← effect v sp m s u op)

theorem blockBytes (rep : Represents v m sp s) (width : s.layout.frameSize = 112)
    {ops : List (Nat × Instr)} (area : ∀ inst ∈ ops, Access lo hi inst.2)
    (ok : block ctx ops s = some u) :
    ∃ n, checked ctx v sp ops s m = some (u,n) ∧ Represents v n sp u ∧
      Writes sp lo hi m n := by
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

private theorem saveDomain : ∀ inst ∈ saves, Access 16 112 inst.2 := by
  simp only [saves, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro
                | exact .two (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem restoreDomain : ∀ inst ∈ restores, Access 16 112 inst.2 := by
  simp only [restores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro
                | exact .two (by decide) (by decide) (by decide) (by decide) (by decide)

theorem headSpills {fast : Bool} {t : Totals} (rep : Represents v m sp (atHead fast t)) :
    read64 m (addr sp 8) = some t.pl ∧
    (fast = false → read64 m (addr sp 0) = some t.ql) := by
  refine ⟨rep.wordAt (k := 8) (by decide) (by rfl), ?_⟩
  intro checked
  subst fast
  exact rep.wordAt (k := 0) (by decide) (by rfl)

def entered : CPU := {abi with frame := true}
def savedCPU (ctx : Context) : CPU := (block ctx saves entered).getD abi

private theorem savedAbove (ctx : Context) (hk : slot k)
    (ready : initialized ((savedCPU ctx).stack k)) : 16 ≤ k := by
  by_cases high : 16 ≤ k
  · exact high
  have aligned := hk.2
  have : k = 0 ∨ k = 8 := by omega
  rcases this with rfl | rfl <;> exact nomatch ready

/-- All twelve incoming words are still present after any changes to
the two spill words. Scratch registers may all be clobbered. -/
private theorem retains (rep : Represents v m sp (savedCPU ctx))
    (change : Writes sp 0 16 m n) (scratch : Bank) :
    Represents v n sp {savedCPU ctx with x := scratch} := by
  refine ⟨rep.toValid, ?_⟩
  intro k hk ready i lt
  change n _ = some (lane (bits v ((savedCPU ctx).stack k)) i)
  rw [← rep.bytes k hk ready i lt]
  apply Classical.byContradiction
  intro ne
  have bound := change _ ne
  have high := savedAbove ctx hk ready
  have pos := ((slotAddress rep.toValid hk).2.2 i lt).1
  omega

private theorem unchanged {ops : List (Nat × Instr)}
    (loads : ∀ inst ∈ ops, ∃ d e k, inst.2 = Instr.pair true d e 31 k)
    (ok : checked ctx v sp ops s m = some (u,n)) : n = m := by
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

/-- The prologue writes only the save area. After arbitrary writes to
the lower spill band and arbitrary register clobbers, the decoded six
paired loads restore the original tags with their original bits. -/
theorem saveRestore (ctx : Context) (v : Values) (m : Memory) (valid : Valid sp) :
    transfer ctx abi .enter = some entered ∧
    ∃ n, checked ctx v sp saves entered m = some (savedCPU ctx,n) ∧
      Writes sp 16 112 m n ∧
      ∀ w, Writes sp 0 16 n w → ∀ scratch : Bank, ∃ u out,
        checked ctx v sp restores {savedCPU ctx with x := scratch} w = some (u,w) ∧
        transfer ctx u .leave = some out ∧ out.frame = false ∧
        (savedSlots.all fun (_,r) => saved (out.x r) r) = true := by
  have start : Represents v m sp entered := ⟨valid, fun _ _ h => nomatch h⟩
  obtain ⟨n, did, rep, bounds⟩ := blockBytes (ctx := ctx) start rfl saveDomain
    (show block ctx saves entered = some (savedCPU ctx) by rfl)
  refine ⟨rfl, n, did, bounds, ?_⟩
  intro w writes scratch
  let pre := {savedCPU ctx with x := scratch}
  let u := (block ctx restores pre).getD abi
  obtain ⟨post, ran, _, _⟩ := blockBytes (ctx := ctx) (retains rep writes scratch)
    rfl restoreDomain (show block ctx restores pre = some u by rfl)
  have noWrites : post = w := by
    apply unchanged _ ran
    simp [restores]
  subst post
  exact ⟨u, _, ran, rfl, rfl, rfl⟩

-- These changed displacements respectively overlap the save band, select
-- the other spill, write into the caller argument and miss the LR save.
example : sites 0 (image.set 196 0xa900c7fa) ≠ some expected := by decide +kernel
example : sites 0 (image.set 277 0xf94003e9) ≠ some expected := by decide +kernel
example : sites 0 (image.set 51 0xf9003bf1) ≠ some expected := by decide +kernel
example : sites 0 (image.set 280 0xa9447bfd) ≠ some expected := by decide +kernel

#print axioms linkedSlots
#print axioms slotAddress
#print axioms preserveCaller
#print axioms transferBytes
#print axioms spillDomain
#print axioms blockBytes
#print axioms headSpills
#print axioms saveRestore
end NiuePay.A64.Room.FrameMemory
