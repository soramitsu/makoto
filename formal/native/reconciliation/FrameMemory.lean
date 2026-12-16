import RoomIteration
import FrameBytes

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

abbrev Valid := FrameBytes.Valid .pay
abbrev slot := FrameBytes.slot .pay
abbrev addr := FrameBytes.addr .pay
abbrev Writes := FrameBytes.Writes .pay
abbrev Represents := FrameBytes.Represents .pay
abbrev Access := FrameBytes.Access .pay
abbrev effect := FrameBytes.effect .pay
abbrev checked := FrameBytes.checked .pay
export FrameBytes (Values bits block)

variable {sp tp : Word} {k j i : Nat} {m n w : Memory} {s u : CPU} {ctx : Context}
  {base : Bases} {lengths : Lengths} {rows : List Row}

variable {v : Values} {x : Cell} {lo hi : Nat}

theorem slotAddress (valid : Valid sp) (hk : slot k) :
    (addr sp k).toNat = sp.toNat - 112 + k ∧ (addr sp k).toNat % 8 = 0 ∧
    ∀ i, i < 8 → (offset (addr sp k) i).toNat = sp.toNat - 112 + k + i ∧
      (frameArea .pay sp).contains (offset (addr sp k) i) :=
  FrameBytes.slotAddress valid hk

theorem Writes.refl {lo hi : Nat} (sp : Word) (m : Memory) : Writes sp lo hi m m :=
  FrameBytes.Writes.refl sp m

theorem Writes.trans {lo hi : Nat} (a : Writes sp lo hi m n) (b : Writes sp lo hi n w) :
    Writes sp lo hi m w :=
  FrameBytes.Writes.trans a b

theorem localWrites {lo hi : Nat} (update : Writes sp lo hi m n) (bound : hi ≤ 112)
    (sep : Separation base lengths .pay tp sp) :
    LocalWrites m n base lengths .pay tp sp :=
  FrameBytes.localWrites update bound sep

theorem preserveCaller {lo hi : Nat} {t : Totals}
    (update : Writes sp lo hi m n) (bound : hi ≤ 112)
    (sep : Separation base lengths .pay tp sp)
    (apart : (totalsArea tp).separate (frameArea .pay sp))
    (backing : Backing m base lengths rows) (input : RecordMemory.Represents m tp t) :
    Backing n base lengths rows ∧ RecordMemory.Represents n tp t :=
  FrameBytes.preserveCaller update bound sep apart backing input

theorem Represents.wordAt (rep : Represents v m sp s) (hk : slot k)
    (ready : initialized (s.stack k)) :
    read64 m (addr sp k) = some (bits v (s.stack k)) :=
  FrameBytes.Represents.wordAt rep hk ready

theorem transferBytes (rep : Represents v m sp s) (width : s.layout.frameSize = 112)
    {op : Instr} (access : Access lo hi op) (ok : transfer ctx s op = some u) :
    ∃ n, effect v sp m s u op = some n ∧ Represents v n sp u ∧
      Writes sp lo hi m n ∧ u.layout.frameSize = 112 :=
  FrameBytes.transferBytes rep width access ok

theorem blockBytes (rep : Represents v m sp s) (width : s.layout.frameSize = 112)
    {ops : List (Nat × Instr)} (area : ∀ inst ∈ ops, Access lo hi inst.2)
    (ok : block ctx ops s = some u) :
    ∃ n, checked ctx v sp ops s m = some (u,n) ∧ Represents v n sp u ∧
      Writes sp lo hi m n :=
  FrameBytes.blockBytes rep width area ok

/-- Entire spill access domain of the decoded image. Neither lane of
the paired write at 196 may overlap the first save at offset 16. -/
theorem spillDomain : ∀ inst ∈ spills, Access 0 16 inst.2 := by
  simp only [spills, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro
                | exact .one (by decide) (by decide) (by decide)
                | exact .two (by decide) (by decide) (by decide) (by decide) (by decide)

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
  obtain ⟨post, ran, _, _⟩ := blockBytes (ctx := ctx) (FrameBytes.retains rep (fun _ => savedAbove ctx) writes scratch)
    rfl restoreDomain (show block ctx restores pre = some u by rfl)
  have noWrites : post = w := by
    apply FrameBytes.unchanged _ ran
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
