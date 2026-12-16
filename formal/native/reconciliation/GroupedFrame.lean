import GroupedIteration
import FrameBytes
import DescriptorMemory

/-!
The grouped executable saves twelve registers at [32,128) and keeps
two adjusted pointers in [16,32). Only the checked maintenance path
needs [0,16), to retain the old scheduled total for overflow rollback.
The eighth descriptor address is the next word above the frame.
-/
namespace NiuePay.A64.Grouped.FrameMemory
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Fail closed even when an undecodable word is unrelated to SP. -/
def sites : Nat → List Nat → Option (List (Nat × Instr))
  | _, [] => some []
  | pc, word :: words => do
    let op ← decodeGrouped pc word
    let rest ← sites (pc+1) words
    match op with
    | .base inst =>
      match inst with
      | .enter | .leave | .enter128 | .leave128
      | .memory _ _ 31 _ | .pair _ _ _ 31 _ => return (pc,inst) :: rest
      | _ => return rest
    | _ => return rest

def saves : List (Nat × Instr) := [
  (1,.pair false 28 27 31 32), (2,.pair false 26 25 31 48),
  (3,.pair false 24 23 31 64), (4,.pair false 22 21 31 80),
  (5,.pair false 20 19 31 96), (6,.pair false 29 30 31 112)]

def spills : List (Nat × Instr) := [
  (42,.memory false 8 31 24), (52,.memory false 3 31 16),
  (91,.memory true 3 31 16), (105,.memory true 14 31 24),
  (140,.pair false 14 13 31 0), (161,.memory true 3 31 16),
  (175,.memory true 14 31 24), (278,.pair true 2 13 31 0)]

def restores : List (Nat × Instr) := [
  (209,.pair true 29 30 31 112), (210,.pair true 20 19 31 96),
  (211,.pair true 22 21 31 80), (212,.pair true 24 23 31 64),
  (213,.pair true 26 25 31 48), (214,.pair true 28 27 31 32)]

def expected : List (Nat × Instr) :=
  [(0,.enter128)] ++ saves ++ [(31,.memory true 10 31 128)] ++
    spills.take 7 ++ restores ++ [(215,.leave128)] ++ spills.drop 7

theorem linkedSlots : sites 0 image = some expected := by rfl

abbrev Valid := FrameBytes.Valid .carry
abbrev slot := FrameBytes.slot .carry
abbrev addr := FrameBytes.addr .carry
abbrev Writes := FrameBytes.Writes .carry
abbrev Represents := FrameBytes.Represents .carry
abbrev Access := FrameBytes.Access .carry
abbrev effect := FrameBytes.effect .carry
abbrev checked := FrameBytes.checked .carry
export FrameBytes (Values bits block)

variable {sp tp : Word} {k j i : Nat} {m n w : Memory} {s u : CPU} {ctx : Context}
  {base : Bases} {lengths : Lengths} {rows : List Row}

variable {v : Values} {x : Cell} {lo hi : Nat}

theorem slotAddress (valid : Valid sp) (hk : slot k) :
    (addr sp k).toNat = sp.toNat - 128 + k ∧ (addr sp k).toNat % 8 = 0 ∧
    ∀ i, i < 8 → (offset (addr sp k) i).toNat = sp.toNat - 128 + k + i ∧
      (frameArea .carry sp).contains (offset (addr sp k) i) :=
  FrameBytes.slotAddress valid hk

theorem preserveCaller {lo hi : Nat} {t : Totals}
    (update : Writes sp lo hi m n) (bound : hi ≤ 128)
    (sep : Separation base lengths .carry tp sp)
    (apart : (totalsArea tp).separate (frameArea .carry sp))
    (backing : Backing m base lengths rows) (input : RecordMemory.Represents m tp t) :
    Backing n base lengths rows ∧ RecordMemory.Represents n tp t :=
  FrameBytes.preserveCaller update bound sep apart backing input

theorem transferBytes (rep : Represents v m sp s) (width : s.layout.frameSize = 128)
    {op : Instr} (access : Access lo hi op) (ok : transfer ctx s op = some u) :
    ∃ n, effect v sp m s u op = some n ∧ Represents v n sp u ∧
      Writes sp lo hi m n ∧ u.layout.frameSize = 128 :=
  FrameBytes.transferBytes rep width access ok

theorem blockBytes (rep : Represents v m sp s) (width : s.layout.frameSize = 128)
    {ops : List (Nat × Instr)} (area : ∀ inst ∈ ops, Access lo hi inst.2)
    (ok : block ctx ops s = some u) :
    ∃ n, checked ctx v sp ops s m = some (u,n) ∧ Represents v n sp u ∧
      Writes sp lo hi m n :=
  FrameBytes.blockBytes rep width area ok

/-- Entire spill access domain of the decoded image. The 32-byte
region ends immediately before the first save. -/
theorem spillDomain : ∀ inst ∈ spills, Access 0 32 inst.2 := by
  simp only [spills, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro
                | exact .one (by decide) (by decide) (by decide)
                | exact .two (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem saveDomain : ∀ inst ∈ saves, Access 32 128 inst.2 := by
  simp only [saves, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro
                | exact .two (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem restoreDomain : ∀ inst ∈ restores, Access 32 128 inst.2 := by
  simp only [restores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro
                | exact .two (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Interpret the data tags using the adapter's lower bound and strides. -/
def withColumns (v : Values) (regs : Regs) (base : Bases) : Values :=
  {v with other := fun cell => (concrete regs base cell).getD (v.other cell)}

variable {regs : Regs} {t : Totals}

theorem headSpills {fast : Bool}
    (rep : Represents (withColumns v regs base) m sp (atHead fast t)) :
    read64 m (addr sp 16) = some (adjusted regs base 7) ∧
    read64 m (addr sp 24) = some (adjusted regs base 6) :=
  ⟨rep.wordAt (k := 16) (by decide) (by rfl), rep.wordAt (k := 24) (by decide) (by rfl)⟩

/-- The move at 138 copies the scheduled low limb to x14. Only x14,
x13 and the stack are live for the paired store at 140. -/
def before (t : Totals) : CPU :=
  (atHead false t).put 14 (.word t.sl)

def snapshot (t : Totals) : CPU :=
  {before t with stack := write (write (before t).stack 0 (.word t.sl)) 8 (.word t.sh)}

/-- Across arbitrary register and flag clobbers, word 278 restores the
original high and low limbs, leaving both descriptor pointers intact. -/
theorem reloadTotals (ctx : Context)
    (rep : Represents (withColumns v regs base) m sp (atHead false t)) :
    let values := withColumns v regs base
    transfer ctx (before t) (.pair false 14 13 31 0) = some (snapshot t) ∧
    ∃ n, effect values sp m (before t) (snapshot t) (.pair false 14 13 31 0) = some n ∧
      Writes sp 0 16 m n ∧
      read64 n (addr sp 16) = some (adjusted regs base 7) ∧
      read64 n (addr sp 24) = some (adjusted regs base 6) ∧
      ∀ (scratch : Bank) (flags : Flags),
        let pre := {snapshot t with x := scratch, flags := flags}
        ∃ out, transfer ctx pre (.pair true 2 13 31 0) = some out ∧
          effect values sp n pre out (.pair true 2 13 31 0) = some n ∧
          out.x 2 = .word t.sl ∧ out.x 13 = .word t.sh := by
  let values := withColumns v regs base
  have init : Represents values m sp (before t) := ⟨rep.toValid, rep.bytes⟩
  have saved : transfer ctx (before t) (.pair false 14 13 31 0) = some (snapshot t) := rfl
  have site : Access 0 16 (.pair false 14 13 31 0) :=
    .two (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n, wrote, live, changes, _⟩ := transferBytes init rfl site saved
  refine ⟨saved, n, wrote, changes, live.wordAt (k := 16) (by decide) (by rfl),
    live.wordAt (k := 24) (by decide) (by rfl), ?_⟩
  intro scratch flags pre
  let out := (pre.put 2 (.word t.sl)).put 13 (.word t.sh)
  have low : read64 n (addr sp 0) = some t.sl := live.wordAt (k := 0) (by decide) (by rfl)
  have high : read64 n (addr sp 8) = some t.sh := live.wordAt (k := 8) (by decide) (by rfl)
  refine ⟨out, rfl, ?_, rfl, rfl⟩
  simp [effect, FrameBytes.effect, low, high, guard, out, CPU.put, write, bits]

def caller : CPU := {abi with layout := .carry}
def entered : CPU := {caller with frame := true}
def savedCPU (ctx : Context) : CPU := (block ctx saves entered).getD caller

/-- Loads at 41 and 43 place the two data pointers in x8 and x3. Only the source register and the frame are relevant to each store. -/
def firstStore (ctx : Context) : CPU :=
  (savedCPU ctx).put 8 (.data 6)

def firstDone (ctx : Context) : CPU :=
  {firstStore ctx with stack := write (savedCPU ctx).stack 24 (.data 6)}

def secondStore (ctx : Context) : CPU :=
  (firstDone ctx).put 3 (.data 7)

def secondDone (ctx : Context) : CPU :=
  {secondStore ctx with stack := write (firstDone ctx).stack 16 (.data 7)}

private theorem headStack (ctx : Context) (fast : Bool) (t : Totals) (hk : slot k) :
    (atHead fast t).stack k = (secondDone ctx).stack k := by
  change k < 128 ∧ k % 8 = 0 at hk
  have : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 40 ∨ k = 48 ∨ k = 56 ∨
      k = 64 ∨ k = 72 ∨ k = 80 ∨ k = 88 ∨ k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- The six saves and the two stores suffice to establish the physical
head invariant, starting with arbitrary bytes in the private frame. -/
theorem storePointers (ctx : Context) (v : Values) (regs : Regs) (base : Bases)
    (m : Memory) (valid : Valid sp) :
    let values := withColumns v regs base
    ∃ a b n, checked ctx values sp saves entered m = some (savedCPU ctx,a) ∧
      transfer ctx (firstStore ctx) (.memory false 8 31 24) = some (firstDone ctx) ∧
      effect values sp a (firstStore ctx) (firstDone ctx) (.memory false 8 31 24) = some b ∧
      transfer ctx (secondStore ctx) (.memory false 3 31 16) = some (secondDone ctx) ∧
      effect values sp b (secondStore ctx) (secondDone ctx) (.memory false 3 31 16) = some n ∧
      Writes sp 32 128 m a ∧ Writes sp 16 32 a n ∧
      ∀ fast t, Represents values n sp (atHead fast t) := by
  let values := withColumns v regs base
  have init : Represents values m sp entered := ⟨valid, fun _ _ h => nomatch h⟩
  obtain ⟨a, saved, aRep, saveRange⟩ := blockBytes (ctx := ctx) init rfl saveDomain
    (show block ctx saves entered = some (savedCPU ctx) by rfl)
  have first : Represents values a sp (firstStore ctx) := ⟨valid, aRep.bytes⟩
  obtain ⟨b, wrote, bRep, one, _⟩ := transferBytes first rfl
    (show Access 16 32 (.memory false 8 31 24) from .one (by decide) (by decide) (by decide))
    (show transfer ctx (firstStore ctx) (.memory false 8 31 24) = some (firstDone ctx) by rfl)
  have second : Represents values b sp (secondStore ctx) := ⟨valid, bRep.bytes⟩
  obtain ⟨n, wrote', nRep, two, _⟩ := transferBytes second rfl
    (show Access 16 32 (.memory false 3 31 16) from .one (by decide) (by decide) (by decide))
    (show transfer ctx (secondStore ctx) (.memory false 3 31 16) = some (secondDone ctx) by rfl)
  refine ⟨a, b, n, saved, rfl, wrote, rfl, wrote', saveRange, one.trans two, ?_⟩
  intro fast t
  refine ⟨valid, ?_⟩
  intro k hk ready
  rw [headStack ctx fast t hk] at ready ⊢
  exact nRep.bytes k hk ready

private theorem savedAbove (ctx : Context) (hk : slot k)
    (ready : initialized ((savedCPU ctx).stack k)) : 32 ≤ k := by
  by_cases high : 32 ≤ k
  · exact high
  have aligned := hk.2
  have : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact nomatch ready

/-- The prologue writes only the save area. After arbitrary writes to
the lower spill band and arbitrary register clobbers, the decoded six
paired loads restore the original tags with their original bits. -/
theorem saveRestore (ctx : Context) (v : Values) (m : Memory) (valid : Valid sp) :
    transfer ctx caller .enter128 = some entered ∧
    ∃ n, checked ctx v sp saves entered m = some (savedCPU ctx,n) ∧
      Writes sp 32 128 m n ∧
      ∀ w, Writes sp 0 32 n w → ∀ scratch : Bank, ∃ u out,
        checked ctx v sp restores {savedCPU ctx with x := scratch} w = some (u,w) ∧
        transfer ctx u .leave128 = some out ∧ out.frame = false ∧
        (Layout.carry.saved.all fun (_,r) => saved (out.x r) r) = true := by
  have start : Represents v m sp entered := ⟨valid, fun _ _ h => nomatch h⟩
  obtain ⟨n, did, rep, bounds⟩ := blockBytes (ctx := ctx) start rfl saveDomain
    (show block ctx saves entered = some (savedCPU ctx) by rfl)
  refine ⟨rfl, n, did, bounds, ?_⟩
  intro w writes scratch
  let pre := {savedCPU ctx with x := scratch}
  let u := (block ctx restores pre).getD caller
  obtain ⟨post, ran, _, _⟩ := blockBytes (ctx := ctx) (FrameBytes.retains rep (fun _ => savedAbove ctx) writes scratch)
    rfl restoreDomain (show block ctx restores pre = some u by rfl)
  have noWrites : post = w := by
    apply FrameBytes.unchanged _ ran
    simp [restores]
  subst post
  exact ⟨u, _, ran, rfl, rfl, rfl⟩

-- The changed displacements overwrite the pointers, select the flags
-- instead of fees, reach the caller argument, and miss the LR save.
example : sites 0 (image.set 140 0xa90137ee) ≠ some expected := by decide +kernel
example : sites 0 (image.set 105 0xf9400bee) ≠ some expected := by decide +kernel
example : sites 0 (image.set 42 0xf90043e8) ≠ some expected := by decide +kernel
example : sites 0 (image.set 209 0xa9467bfd) ≠ some expected := by decide +kernel

#print axioms linkedSlots
#print axioms slotAddress
#print axioms preserveCaller
#print axioms transferBytes
#print axioms spillDomain
#print axioms blockBytes
#print axioms storePointers
#print axioms headSpills
#print axioms reloadTotals
#print axioms saveRestore
end NiuePay.A64.Grouped.FrameMemory
