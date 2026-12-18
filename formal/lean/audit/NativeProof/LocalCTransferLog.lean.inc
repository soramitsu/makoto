import LocalCMove
import LocalCPrint

/-!
Transfer logging for the C move wrapper. Clock provides the by-value
inputs of the global reads. The wrapper, its memory primitive and the
private helpers leave the event count unchanged. Save the tick and
width across the move and use the destination only after that move.
File 4 is private. Successful open and close, private file identity and
system resource checks are environmental conditions. No measured trace
or final contents are arguments to the transfer theorem.
-/
namespace NativeProof.LocalCTransferLog
open LocalCFrame (Action Memory Visible Agree install)
open LocalCEvaluation (Tree Policy Eval Files Ready Inserts chain matchesFiles)
open LocalCMove (Observer Readable Valid original instrumented effect)
open LocalStdioForward (Piece Answer)
open LocalCPrint (positive output Allowed limit readyPositive readyLog)

structure Clock where
  row : Nat
  tick : Nat
  inside : Bool
  opened : Bool

structure ValidClock (c : Clock) : Prop where
  rowLo : 1 ≤ c.row
  rowHi : c.row ≤ 35
  count : c.tick < 2^64
  inside : c.inside = true
  closed : c.opened = false

structure Saved where
  tick : Nat
  width : Nat
  opened : Bool

def save (c : Clock) (n : Nat) (openOK : Bool) : Saved := ⟨c.tick, n, openOK⟩

-- "T %zu %zu %u %" PRIuPTR " %zu " and " %" PRIuPTR " ".
def header (row tick kind src n : Nat) : List Piece :=
  [.text [84,32], .decimal row, .text [32], .decimal tick, .text [32], .decimal kind,
   .text [32], .decimal src, .text [32], .decimal n, .text [32]]

def trailer (dst : Nat) : List Piece := [.text [32], .decimal dst, .text [32]]

def publish (ps : List Piece) (next : Tree Unit) : Tree Unit :=
  .log 4 (.formatted ps) (some (output ps).length) (some (output ps)) true (positive next)

-- The successful fputc result is an unsigned character, distinct from EOF.
def closeLog (closeOK : Bool) : Tree Unit :=
  .log 4 (.putc 10) (some 10) none true fun ans =>
    match ans with
    | .value _ => if closeOK then .done () else .stop
    | .success => .stop

def beginCall (hex : Observer) (c : Clock) (kind src n : Nat) (openOK : Bool) : Tree Unit :=
  if c.inside = true ∧ c.row ≤ 35 ∧ src ≠ 0 then
    if c.opened = false ∧ c.row ≠ 0 ∧ c.row ≤ 35 + 1 then
      let saved := save c n openOK
      if saved.opened then
        publish (header c.row saved.tick kind src n) (hex src n)
      else .stop
    else .stop
  else .stop

def endCall (hex : Observer) (eventCount : Nat) (saved : Saved)
    (dst : Nat) (closeOK : Bool) : Tree Unit :=
  if saved.opened = true ∧ saved.tick = eventCount ∧ dst ≠ 0 then
    publish (trailer dst) (chain (fun _ => closeLog closeOK) (hex dst saved.width))
  else .stop

def before (hex : Observer) (c : Clock) (overlap : Bool) : Observer := fun src n =>
  beginCall hex c (if overlap then 4 else 0) src n true

def after (hex : Observer) (c : Clock) : Observer := fun dst n =>
  endCall hex c.tick (save c n true) dst true

variable {v : Visible} {m t : Memory} {f g : Files} {p : Policy}
  {hex : Observer} {d s n kind : Nat} {c : Clock} {overlap : Bool}

theorem publishInserts {r next : Tree Unit} (ps : List Piece) (added : Inserts v r next) :
    Inserts v r (publish ps next) := by
  apply Inserts.log (Nat.le_refl _)
  intro ans
  cases ans with
  | success => exact .stop
  | value n =>
    rw [positive]
    split
    · exact added
    · exact .stop

theorem closeInserts (closeOK : Bool) : Inserts v (.done ()) (closeLog closeOK) := by
  apply Inserts.log (Nat.le_refl _)
  intro ans
  cases ans with
  | success => exact .stop
  | value n =>
    cases closeOK
    · exact .stop
    · exact .done

theorem beginInserts (hx : ∀ a n, Inserts v (.done ()) (hex a n)) (openOK : Bool) :
    Inserts v (.done ()) (beginCall hex c kind s n openOK) := by
  unfold beginCall
  split
  · split
    · simp only
      split
      · exact publishInserts _ (hx _ _)
      · exact .stop
    · exact .stop
  · exact .stop

theorem endInserts (hx : ∀ a n, Inserts v (.done ()) (hex a n))
    (eventCount : Nat) (saved : Saved) (closeOK : Bool) :
    Inserts v (.done ()) (endCall hex eventCount saved d closeOK) := by
  unfold endCall
  split
  · exact publishInserts _ (LocalCEvaluation.sequence (k := fun _ => .done ())
      (l := fun _ => closeLog closeOK) (hx d saved.width) (fun _ => closeInserts closeOK))
  · exact .stop

theorem closeReady (p : Policy) (m : Memory) (f : Files) : Ready p (closeLog true) m f :=
  readyLog (.putc 10) True.intro

theorem beginReady
    (hr : ∀ a w u h, a ≠ 0 → a+w < 2^64 → w ≤ 48*8 →
      Readable u a w → Ready p (hex a w) u h)
    (clock : ValidClock c) (tag : kind < 2^32) (src : s ≠ 0) (last : s+n < 2^64)
    (size : n ≤ 48*8) (input : Readable m s n) :
    Ready p (beginCall hex c kind s n true) m f := by
  have rowHi := clock.rowHi
  have rowLo := clock.rowLo
  have ticks := clock.count
  have openFile : c.opened = false ∧ c.row ≠ 0 ∧ c.row ≤ 35+1 :=
    ⟨clock.closed, by omega, by omega⟩
  rw [beginCall, if_pos ⟨clock.inside, rowHi, src⟩, if_pos openFile]
  change Ready p (publish (header c.row c.tick kind s n) (hex s n)) m f
  apply readyPositive (by simp [header])
  · simp [header, Allowed]
    omega
  · change 107 < 4096
    decide
  · exact hr s n m _ src last size input

theorem endReady
    (hx : ∀ a n, Inserts v (.done ()) (hex a n))
    (hr : ∀ a w u h, a ≠ 0 → a+w < 2^64 → w ≤ 48*8 →
      Readable u a w → Ready p (hex a w) u h)
    {saved : Saved} {eventCount : Nat} (active : saved.opened = true)
    (same : saved.tick = eventCount) (dst : d ≠ 0) (last : d+saved.width < 2^64)
    (size : saved.width ≤ 48*8) (output : Readable m d saved.width) :
    Ready p (endCall hex eventCount saved d true) m f := by
  rw [endCall, if_pos ⟨active, same, dst⟩]
  apply readyPositive (by simp [trailer])
  · simp [trailer, Allowed]
    omega
  · change 22 < 4096
    decide
  · exact LocalCMove.continueReady (hx d saved.width)
      (hr d saved.width m _ dst last size output) (fun u h _ => closeReady p u h)

-- The primitive's input and output sizes are the same saved width n. Its
-- result and the ordered list of retained effects come from execution.
theorem transfer
    (hx : ∀ a n, Inserts v (.done ()) (hex a n))
    (hr : ∀ a w u h, a ≠ 0 → a+w < 2^64 → w ≤ 48*8 →
      Readable u a w → Ready p (hex a w) u h)
    (clock : ValidClock c) (valid : Valid v m d s n overlap)
    (mem : Agree v m t) (io : matchesFiles f g) :
    let raw := original d s n overlap
    let measured := instrumented (before hex c overlap) (after hex c) d s n overlap
    let e := effect m d s n overlap
    let a := Action.move d s n overlap
    let final := install m a e
    Inserts v raw measured ∧ Ready p measured t g ∧ e.result = .address d ∧
    Eval p raw m f e final f [.access a e] ∧
    ∃ u h, Eval p measured t g e u h [.access a e] ∧
      Agree v final u ∧ matchesFiles f h := by
  have pre : Inserts v (.done ()) (before hex c overlap s n) := beginInserts hx true
  have post : Inserts v (.done ()) (after hex c d n) :=
    endInserts hx c.tick (save c n true) true
  have tag : (if overlap then 4 else 0) < 2^32 := by split <;> decide
  have start : Readable t s n → Ready p (before hex c overlap s n) t g :=
    beginReady hr clock tag valid.src valid.srcEnd valid.width
  have finish : ∀ u h, Readable u d n → Ready p (after hex c d n) u h :=
    fun _ _ => endReady hx hr (saved := save c n true) rfl rfl
      valid.dst valid.dstEnd valid.width
  have readable : Readable t s n := by
    intro i bound
    rw [← mem (s+i) (valid.source i bound)]
    exact valid.input i bound
  exact ⟨LocalCMove.inserts valid.source valid.target pre post,
    LocalCMove.ready valid.source valid.target pre post (start readable) finish,
    LocalCMove.execute valid mem io pre post start finish⟩

theorem blocked (hex : Observer) :
    let c := Clock.mk 1 3 true false
    beginCall hex {c with inside := false} 0 8 24 true = .stop ∧
    beginCall hex {c with row := 36} 0 8 24 true = .stop ∧
    beginCall hex c 0 0 24 true = .stop ∧
    beginCall hex {c with opened := true} 0 8 24 true = .stop ∧
    beginCall hex {c with row := 0} 0 8 24 true = .stop ∧
    beginCall hex c 0 8 24 false = .stop ∧
    endCall hex 3 (save c 24 false) 8 true = .stop ∧
    endCall hex 4 (save c 24 true) 8 true = .stop ∧
    endCall hex 3 (save c 24 true) 0 true = .stop := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem failedClose (p : Policy) (m : Memory) (f : Files) :
    ¬ Ready p (closeLog false) m f := by
  have got : LocalStdioForward.checked p (f 4) (.putc 10) (some 10) none true =
      .done (LocalStdioEffects.write true p (f 4) [10]) (.value 10) (some [10]) :=
    LocalCPrint.checkedStep p (f 4) (.putc 10)
  simp [Ready, closeLog, got]

run_cmd do
  checkNativeProofAxioms ``publishInserts
  checkNativeProofAxioms ``closeInserts
  checkNativeProofAxioms ``beginInserts
  checkNativeProofAxioms ``endInserts
  checkNativeProofAxioms ``closeReady
  checkNativeProofAxioms ``beginReady
  checkNativeProofAxioms ``endReady
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``blocked
  checkNativeProofAxioms ``failedClose

end NativeProof.LocalCTransferLog
