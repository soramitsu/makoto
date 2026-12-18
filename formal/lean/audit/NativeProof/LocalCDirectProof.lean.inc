import LocalCDirectTypes
import LocalCDirectTests
import LocalCInterleave
import LocalCTestRetained
import LocalCStored

/-!
Endpoint statements over the checked file literals, the intended plan
and arbitrary live bindings. No observed trace or assumed insertion
relation is an argument. The call sequence itself is conditional on
the plan, and lexical environments and C library contracts are inputs.
-/
namespace NativeProof.LocalCDirect
open LocalCFrame (Memory Visible Agree)
open LocalCEvaluation (Policy Files matchesFiles Inserts Ready Eval)
open LocalCTransferLog (Clock)
open LocalCTransferPlan (Call calls)
open LocalCMoveArgs (Args ShiftSlots GrowthSlots shiftArgs growthArgs)
open LocalCGrowRequest (oldSize newSize Storage)
open LocalCInterleave
open LocalCTest
open LocalCSplice (Fits program driver samples)

variable {v : Visible} {m t : Memory} {f g : Files} {c : Clock} {a : Call}

def Wrapped (p : Policy) (v : Visible) (m t : Memory) (f g : Files)
    (a : Call) (site : LocalCGrammar.Site) (r : Read Args) (q : Args) (ps : List Nat) :=
  Fits program raw measured ∧ LocalCGrammar.siteAt raw measured site ∧
  transfers = LocalCGrammar.transferUnit LocalCHex.body ∧
  LocalCTransferCall.PreservedAt p v m t f g a.clock site r q ps

theorem shifted {x : ShiftSlots} {header base : Nat} {schedule : List Shift}
    (p : Policy) (mem : Agree v m t) (io : matchesFiles f g)
    (seen : a ∈ calls) (kind : a.op.kind = 4) (allowed : legal shiftLabels shiftNeeds schedule = true)
    (ptr : word v m x.v0 8 = some header) (data : word v m header 8 = some base)
    (length : word v m (header+8) 8 = some a.edit.len) (index : word v m x.index 8 = a.hit)
    (allocated : LocalCMoveSites.Allocation v m base (a.edit.cap*48))
    (items : LocalCMove.Readable m base (a.edit.len*48)) :
    Wrapped p v m t f g a .shift (start (shiftAddr x) shiftResult schedule)
      (shiftArgs base a.len a.pos) (addresses (shiftAddr x) (shiftValues header base a.len a.pos) schedule) :=
  ⟨processEdits, callers _, helper,
    plannedShift p mem io seen kind allowed ptr data length index allocated items⟩

theorem copied {x : GrowthSlots} {s d : Nat} {schedule : List Grow} {prior : Memory}
    (p : Policy) (mem : Agree v m t) (io : matchesFiles f g)
    (seen : a ∈ calls) (kind : a.op.kind = 0) (allowed : legal growthLabels growthNeeds schedule = true)
    (objects : Storage v m prior x s d a.edit.len a.edit.cap) :
    Wrapped p v m t f g a .growth (start (growthAddr x) growthResult schedule)
      (growthArgs d s (oldSize a.edit.cap) (newSize a.edit.cap))
      (addresses (growthAddr x) (growthValues d s (oldSize a.edit.cap) (newSize a.edit.cap)) schedule) :=
  ⟨processEdits, callers _, helper, plannedGrowth p mem io seen kind allowed objects⟩

def Identified (s : LocalCSample.Site) :=
  (LocalCSample.statement s ∈ measured ∨ LocalCSample.statement s ∈ harness) ∧
  (∃ u ∈ uses, u.site = s ∧ ∃ d ∈ decls, binds u d = true ∧ spelled d) ∧
  locals = sampleUnit ∧ transfers = LocalCGrammar.transferUnit LocalCHex.body

theorem identified {s : LocalCSample.Site} (hit : s ∈ samples) : Identified s :=
  ⟨LocalCSplice.locations hit processEdits tableEdits, typed hit, localLibrary, helper⟩

theorem sampled {s : LocalCSample.Site} {slot : Nat} {test : Bool}
    (p : Policy) (v : Visible) (f : Files) (hit : s ∈ samples)
    (live : LocalCSample.enabled s c test = true →
      LocalCImages.CanOpen c ∧ c.row ≤ 35 ∧ LocalCSample.Live s m slot) :
    Identified s ∧ LocalCImages.Certified v p m f (LocalCSample.execute s c test slot)
      (LocalCSample.result s p m f c test slot) :=
  ⟨identified hit, LocalCSplice.reached hit v p f live⟩

theorem conditionalSample {w : Projection} {err slot : Nat}
    (p : Policy) (f : Files) (o : Order)
    (clock : LocalCImages.CanOpen c) (row : c.row ≤ 35) (ok : w.Input v m err slot) :
    Identified w.sample ∧
    (∃ text, boundAt w.number none text ∧
      renderBound w.number (w.primary err slot) slot false = some text ∧
      LocalCSample.statement w.sample = w.context text) ∧
    ∃ b, result v m (w.test err slot) = some b ∧
      LocalCImages.Certified v p m f (w.observe v o c err slot) (w.files p m f c slot b) := by
  obtain ⟨hit, _, text, site, shown, same⟩ := w.binding err slot
  exact ⟨identified hit, ⟨text, liveSites _ site, shown, same⟩, Projection.certified p f o clock row ok⟩

theorem retained {x y : Nat} (p : Policy) (f : Files) (o : Order)
    (row : Nat × Option String × String) (hit : row ∈ siteSources)
    (keep : additional row.1 = false) (clock : LocalCImages.CanOpen c)
    (within : row.1 ≠ 41 → c.row ≤ 35) (ok : ValidSite v m row.1 x y) :
    let h := fun i => LocalStdioEffects.flush (f i)
    boundAt row.1 row.2.1 row.2.2 ∧
    renderBound row.1 x y true = row.2.1 ∧ renderBound row.1 x y false = some row.2.2 ∧
    ∃ test, siteTest row.1 x y = some test ∧
      Inserts v (run v o (erase test)) (Retained.observe v o c test) ∧
      Ready p (Retained.observe v o c test) m h ∧
      ∃ args es, (Retained.actual o test).val v m = some args ∧ result v m test = some args.truth ∧
        result v m (erase test) = some args.truth ∧
        Eval p (run v o (erase test)) m f args.truth m f es ∧
        Eval p (Retained.observe v o c test) m h args.truth m (Retained.files p h c args test) es := by
  obtain ⟨site, plain, wrapped, test, known, _⟩ := directDecision p f o row hit ok
  exact ⟨site, plain, wrapped, test, known, Retained.atSite p f o clock within known keep ok⟩

run_cmd do
  checkNativeProofAxioms ``shifted
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``identified
  checkNativeProofAxioms ``sampled
  checkNativeProofAxioms ``conditionalSample
  checkNativeProofAxioms ``retained

end NativeProof.LocalCDirect
