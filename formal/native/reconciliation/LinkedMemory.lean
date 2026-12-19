import LinkedHandoff

/-! Between calls, keep the actual memory after publication. Show that a
second setup using those bytes produces exactly the state required by
the ledger-only driver. The eight unused bytes at SP + 8 are never reset. -/
namespace NiuePay.A64.Residual.Adapter
open NiuePay.Batch Bytes Driver
open CallerInput.A64
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def Continuous (base : Word) (m current : Memory) :=
  ∀ q, Stores.outside base q → current q = m q ∨
    (base.toNat - 160 ≤ q.toNat ∧ q.toNat < base.toNat ∧ Replaced base q)

variable {x : Regs} {m current : Memory} {b : Bases} {data : Data} {base h : Word}

theorem stable (valid : Layout m base h 1000000 b data) (live : Continuous base m current) :
    Layout current base h 1000000 b data := by
  have same (q : Word) (away : q.toNat < base.toNat - 704 ∨ base.toNat + 96 ≤ q.toNat) :
      current q = m q := by
    rcases live q (by unfold Stores.outside; omega) with eq|⟨_,_,_⟩
    · exact eq
    · omega
  have header (j : Nat) (small : j < 192) : current (offset h j) = m (offset h j) := by
    apply same
    have fit := valid.headerFit
    have sep := valid.headerApart
    unfold apart at sep
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨valid.room, valid.aligned, valid.headerFit, valid.headerAligned, valid.headerApart,
    ?_, ?_, ?_, valid.columns⟩
  · intro c hc i hi
    rw [header _ (by omega), valid.pointers c hc i hi]
  · intro c hc i hi
    rw [header _ (by omega), valid.lengths c hc i hi]
  · apply Bytes.stable valid.source
    intro c hc q lo hi
    apply same
    have sep := valid.columns c hc
    unfold apart at sep
    change q.toNat < (b c).toNat + (1000000 : Word).toNat * stride c at hi
    omega

theorem refreshed (f : Frame x) (live : Continuous (x 31) m current) (b : Bases) :
    (delivered x current b).mem = Chain.prepare (x 31) current (delivered x m b).mem := by
  funext q
  rw [Chain.prepare]
  split
  next away =>
    rcases live q away with eq | ⟨_,_,replaced⟩
    · exact pointwise x current m b q eq
    · exact replaced x b current m rfl
  next inside => exact outsideFrame f q (.inr (by omega))

theorem carries (f : Frame x) (b : Bases) {after : Memory}
    (pub : Stores.Framed (x 31) (Chain.prepare (x 31) current (delivered x m b).mem) after) :
    Continuous (x 31) m after := by
  intro q away
  rw [pub q away, Chain.prepare]
  unfold Stores.outside at away
  rw [if_pos away]
  by_cases far : outside x q
  · exact .inl (outsideFrame f q far)
  rcases footprint x m b q with eq|replaced
  · exact .inl eq
  · have fit := f.fit
    unfold outside at far
    exact .inr ⟨by omega, by omega, replaced⟩

/-- Execute the guard and descriptor instructions directly from the current
memory. Read the count and status back from the actual adapter return. -/
def one (p : Fetch.Program) (x : Regs) (slide : Word) (scratch : Regs)
    (lo : Word) (current : Memory) : Option (ClosureCalls.ResultPair × Memory) := do
  let c ← selected lo
  let caller := Guard.entered x c slide
  let (y, pc) ← Guard.run caller current
  guard (pc = 34)
  let a ← execute setupWords y current
  let regs := registers a (link slide)
  let result ← Fetch.call p a.mem regs a.sp
  let ret ← Fetch.AdapterExit.execute result.after (Mach.adapterWords.drop 72)
    (Fetch.AdapterExit.returned scratch regs a.sp (Fetch.AdapterExit.continuation slide) result.out)
  guard (ret.pc = caller 30 ∧ ret.x 31 = caller 31 ∧ ret.x 20 = caller 20 ∧ ret.x 19 = caller 19)
  return ((ret.x 0, BitVec.ofNat 8 (ret.x 1).toNat), result.after)

theorem stepAt (p : Fetch.Program) (valid : Layout m (x 31) (x 20) 1000000 b data)
    (live : Continuous (x 31) m current) {s : Totals} (initial : Stores.RecordAt current (x 31) s)
    (slide : Word) (scratch : Regs) (i : Nat) (index : i < 16) :
    let v := window (supply x m b data slide) data (blockStart i) (blockEnd i)
    ∃ out after,
      Fetch.invoke p (Chain.prepare (x 31) current v.mem) v.x v.sp = some (out, after) ∧
      Stores.RecordAt after (x 31) out.totals ∧ Continuous (x 31) m after ∧
      one p x slide scratch (blockStart i) current =
        some ((out.accepted, BitVec.ofNat 8 out.code), after) := by
  intro v
  obtain ⟨c, result, ret, _, _, pick, _, call, pub, _, exit, restore⟩ :=
    exitAt p valid initial slide (fun _ => 0) scratch i index
  obtain ⟨z, selectedAt, entry, ⟨_, ran, setupNow, _⟩, _⟩ :=
    handoffAt (stable valid live) slide i index
  rw [pick] at selectedAt
  cases selectedAt
  let y := Guard.ready (Guard.entered x c slide) 1000000
  have f : Frame y := (setup valid entry).1
  have original : supply x m b data slide (blockStart i) (blockEnd i) =
      part y m b data (link slide) := by rw [supply, pick]; rfl
  have mem : v.mem = (delivered y m b).mem := congrArg Chain.Part.mem original
  have sp : v.sp = (delivered y current b).sp := congrArg Chain.Part.sp original
  have regs : v.x = registers (delivered y current b) (link slide) := congrArg Chain.Part.x original
  have baseEq : v.x 0 = x 31 := (preparedAt valid slide i index).ledger
  have record := pub.bytes
  have frame := pub.other
  rw [baseEq] at record frame
  refine ⟨result.out, result.after, ?_, record, ?_, ?_⟩
  · rw [Fetch.invoke, call]; rfl
  · rw [mem] at frame
    exact carries (x := y) f b frame
  · have actual : (delivered y current b).mem = Chain.prepare (x 31) current v.mem := by
      rw [mem]; exact refreshed f live b
    rw [one, pick]
    simp only [ran, setupNow, guard, if_true, pure, bind, Option.bind]
    rw [actual, ← regs, ← sp, call]
    dsimp only
    rw [exit]
    dsimp only
    rw [if_pos ⟨restore.pc, restore.sp, restore.preserved 20 (by decide) (by decide),
       restore.preserved 19 (by decide) (by decide)⟩]
    dsimp only
    rw [restore.observed]

#print axioms stable
#print axioms refreshed
#print axioms carries
#print axioms stepAt
end NiuePay.A64.Residual.Adapter
