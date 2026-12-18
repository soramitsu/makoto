import LocalCHex
import LocalCTestCondition
import LocalCTransferLog

/-!
The five standalone image, header, release and search helpers. The caller
supplies by-value arguments and the same by-value clock environment as
the move wrapper. Transfer file open and close, destination identity, space
and system I/O are assumed successful. Each conclusion gives the logical
stream after all writes. The anonymous scratch array of transfer_hex is
local to that call and does not escape into the visible memory.
-/
namespace NativeProof.LocalCImages
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Policy Files Eval Tree Inserts Ready chain)
open LocalCTransferLog (Clock closeLog publish)
open LocalStdioForward (Piece)
open LocalCPrint (Allowed limit output checkedStep)
open LocalCHex (hex emit encode snapshot)
open LocalCMove (Readable)

abbrev Code := Tree Unit

structure Certified (v : Visible) (p : Policy) (m : Memory) (f : Files)
    (code : Code) (out : Files) : Prop where
  inserted : Inserts v (.done ()) code
  ready : Ready p code m f
  run : Eval p code m f () m out []

-- transfer_open allows row 36 for the final cleanup.
structure CanOpen (c : Clock) : Prop where
  closed : c.opened = false
  rowLo : 1 ≤ c.row
  rowHi : c.row ≤ 35 + 1
  count : c.tick < 2^64

def line (c : Clock) (ps : List Piece) (next : Code) : Code :=
  if c.opened = false ∧ c.row ≠ 0 ∧ c.row ≤ 35+1 then publish ps next else .stop

def dump (addr n : Nat) := chain (fun _ => closeLog true) (hex addr n)

def textOut (p : Policy) (f : Files) (ps : List Piece) :=
  emit p (emit p f (output ps)) [10]

def imageOut (p : Policy) (m : Memory) (f : Files) (ps : List Piece) (addr n : Nat) :=
  emit p (emit p (emit p f (output ps)) (encode (snapshot m addr n))) [10]

variable {v : Visible} {p : Policy} {m : Memory} {f g : Files} {c : Clock}
  {site addr n : Nat} {ps : List Piece}

private theorem certify {tree : Code} (added : Inserts v (.done ()) tree)
    (exec : Eval p tree m f () m g []) : Certified v p m f tree g :=
  ⟨added, LocalCEvaluation.necessary added exec, exec⟩

private theorem close (v : Visible) (p : Policy) (m : Memory) (f : Files) :
    Certified v p m f (closeLog true) (emit p f [10]) :=
  certify (LocalCTransferLog.closeInserts true)
    (.log (checkedStep p (f 4) (.putc 10)) .done)

private theorem append {q k : Code} {x y : Unit} {u t : Memory} {h : Files} {events}
    (first : Eval p q m f x t g events) (last : Eval p k t g y u h []) :
    Eval p (chain (fun _ => k) q) m f y u h events := by
  induction first with
  | done => exact last
  | access got _ ih => rw [chain]; exact .access got (ih last)
  | probe got _ ih => rw [chain]; exact .probe got (ih last)
  | send got _ ih => rw [chain]; exact .send got (ih last)
  | forward got _ ih => rw [chain]; exact .forward got (ih last)
  | log got _ ih => rw [chain]; exact .log got (ih last)

private theorem dumped (v : Visible) (p : Policy) (f : Files)
    (nonnull : addr ≠ 0) (last : addr+n < 2^64)
    (nonempty : n ≠ 0) (bound : n ≤ 48*8) (read : Readable m addr n) :
    Certified v p m f (dump addr n) (emit p (emit p f (encode (snapshot m addr n))) [10]) := by
  have send := LocalCHex.run p f nonnull last bound read
  rw [if_neg nonempty] at send
  refine certify ?_ (append send (close v p m _).run)
  exact LocalCEvaluation.sequence (k := fun _ => .done ()) (l := fun _ => closeLog true)
    (LocalCHex.inserted addr n) (fun _ => LocalCTransferLog.closeInserts true)

private theorem complete {next : Code} (clock : CanOpen c) (nonempty : ps ≠ [])
    (allowed : ∀ x ∈ ps, Allowed x) (fits : limit ps < 4096)
    (rest : Certified v p m (emit p f (output ps)) next g) :
    Certified v p m f (line c ps next) g := by
  rw [line, if_pos ⟨clock.closed, Nat.ne_of_gt clock.rowLo, clock.rowHi⟩]
  refine certify (LocalCTransferLog.publishInserts ps rest.inserted) ?_
  obtain ⟨bytes, lo, hi⟩ := LocalCPrint.format allowed
  have pos := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr nonempty) lo
  apply Eval.log (checkedStep p (f 4) (.formatted bytes (Nat.lt_of_le_of_lt hi fits)))
  rw [LocalCPrint.positive, if_pos pos]
  exact rest.run

def localParts (c : Clock) (site addr n : Nat) : List Piece :=
  [.text [76,32], .decimal c.row, .text [32], .decimal c.tick, .text [32],
   .decimal site, .text [32], .decimal addr, .text [32], .decimal n, .text [32]]

def sample (c : Clock) (site addr n : Nat) : Code :=
  if addr ≠ 0 ∧ (n = 24 ∨ n = 48) ∧ c.row ≠ 0 ∧ c.row ≤ 35
    then line c (localParts c site addr n) (dump addr n)
    else .stop

theorem sampleSafe (v : Visible) (p : Policy) (f : Files) (clock : CanOpen c)
    (row : c.row ≤ 35) (number : site < 2^32) (nonnull : addr ≠ 0) (last : addr+n < 2^64)
    (size : n = 24 ∨ n = 48) (read : Readable m addr n) :
    Certified v p m f (sample c site addr n) (imageOut p m f (localParts c site addr n) addr n) := by
  have count := clock.count
  rw [sample, if_pos ⟨nonnull, size, Nat.ne_of_gt clock.rowLo, row⟩]
  apply complete clock (by simp [localParts])
  · simp [localParts, Allowed]
    omega
  · change 107 < 4096
    decide
  · exact dumped v p _ nonnull last (by omega) (by omega) read

-- sizeof(mk_s4) for this C layout is 96 bytes.
def imageParts (c : Clock) (phase : Int) (addr : Nat) : List Piece :=
  [.char phase, .text [32], .decimal c.row, .text [32], .decimal c.tick, .text [32],
   .decimal addr, .text [32]]

def image (c : Clock) (phase : Int) (addr : Nat) : Code :=
  line c (imageParts c phase addr) (dump addr 96)

theorem imageSafe (v : Visible) (p : Policy) (f : Files) (clock : CanOpen c) (phase : Int)
    (nonnull : addr ≠ 0) (last : addr+96 < 2^64) (read : Readable m addr 96) :
    Certified v p m f (image c phase addr) (imageOut p m f (imageParts c phase addr) addr 96) := by
  have count := clock.count
  have row := clock.rowHi
  apply complete clock (by simp [imageParts])
  · simp [imageParts, Allowed]
    omega
  · change 65 < 4096
    decide
  · exact dumped v p _ nonnull last (by decide) (by decide) read

def fields (tag : Nat) (c : Clock) (site addr a b : Nat) : List Piece :=
  [.text [tag,32], .decimal c.row, .text [32], .decimal c.tick, .text [32],
   .decimal site, .text [32], .decimal addr, .text [32], .decimal a, .text [32], .decimal b]

def word (c : Clock) (site addr value ok : Nat) : Code :=
  if c.inside = true ∧ addr ≠ 0
    then line c (fields 87 c site addr value ok) (closeLog true)
    else .stop

theorem wordSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (clock : CanOpen c)
    {value ok : Nat} (active : c.inside = true) (number : site < 2^32)
    (nonnull : addr ≠ 0) (address : addr < 2^64) (uint : value < 2^64) (flag : ok < 2^32) :
    Certified v p m f (word c site addr value ok) (textOut p f (fields 87 c site addr value ok)) := by
  have count := clock.count
  have row := clock.rowHi
  rw [word, if_pos ⟨active, nonnull⟩]
  apply complete clock (by simp [fields])
  · simp [fields, Allowed]
    omega
  · change 127 < 4096
    decide
  · exact close v p m _

def release (c : Clock) (site addr extent alignment : Nat) : Code :=
  line c (fields 70 c site addr extent alignment) (closeLog true)

theorem releaseSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (clock : CanOpen c)
    {extent alignment : Nat} (number : site < 2^32) (address : addr < 2^64)
    (size : extent < 2^64) (align : alignment < 2^64) :
    Certified v p m f (release c site addr extent alignment)
      (textOut p f (fields 70 c site addr extent alignment)) := by
  have count := clock.count
  have row := clock.rowHi
  apply complete clock (by simp [fields])
  · simp [fields, Allowed]
    omega
  · change 127 < 4096
    decide
  · exact close v p m _

def searchParts (c : Clock) : List Piece :=
  [.text [83,32], .decimal c.row, .text [32], .decimal c.tick]

def search (c : Clock) : Code := line c (searchParts c) (closeLog true)

theorem searchSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (clock : CanOpen c) :
    Certified v p m f (search c) (textOut p f (searchParts c)) := by
  have count := clock.count
  have row := clock.rowHi
  apply complete clock (by simp [searchParts])
  · simp [searchParts, Allowed]
    omega
  · change 43 < 4096
    decide
  · exact close v p m _

-- At the inserted calls, field addresses are supplied by the caller under
-- the same subobject and pointer-representation contract as LocalCTest.
-- Dereferences of *cap, v0->len, v0->ptr and the one-byte ok are probes.
open LocalCTest (little)
open LocalCFrame (Byte window initialized evaluate install source target legal plan)

def scalar (m : Memory) (addr width : Nat) : Nat :=
  little ((window m ⟨addr,width⟩).map LocalCFrame.value)

theorem scalarFits (addr width : Nat) : scalar m addr width < 256 ^ width := by
  have small : ∀ bs : List Byte, little bs < 256 ^ bs.length := by
    intro bs
    induction bs with
    | nil => decide
    | cons x xs ih =>
      change x.val + 256 * little xs < 256 ^ (xs.length+1)
      rw [Nat.pow_succ]
      omega
  have h := small ((window m ⟨addr,width⟩).map LocalCFrame.value)
  rw [List.length_map] at h
  simpa only [scalar, window, List.length_map, List.length_range] using h

def observe (addr width : Nat) (k : Nat → Code) : Code :=
  .probe (.load addr width) fun e => k (little e.reads)

theorem observeInserts {k : Nat → Code}
    (all : ∀ x, Inserts v (.done ()) (k x)) :
    Inserts v (.done ()) (observe addr n k) :=
  .probe rfl fun _ => all _

theorem observeSafe {k : Nat → Code} (read : Readable m addr n)
    (all : ∀ x, Inserts v (.done ()) (k x))
    (rest : Certified v p m f (k (scalar m addr n)) g) :
    Certified v p m f (observe addr n k) g := by
  let e := plan (.load addr n) (window m ⟨addr,n⟩)
  have live : (window m ⟨addr,n⟩).all initialized = true := by
    apply List.all_eq_true.mpr
    intro cell hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    obtain ⟨b, hb⟩ := read i (List.mem_range.mp hi)
    simp [hb, initialized]
  have got : evaluate m (.load addr n) = some e := by
    simp [evaluate, source, target, legal, live, e, plan]
    simp [window]
  have stable : install m (.load addr n) e = m := by
    funext j
    simp [install, target, LocalCFrame.inside]
  refine certify (observeInserts all) ?_
  apply Eval.probe got
  rw [stable]
  exact rest.run

theorem wordInserts {x flag : Nat} : Inserts v (.done ()) (word c site addr x flag) := by
  rw [word]
  split
  · rw [line]
    split
    · exact LocalCTransferLog.publishInserts _ (LocalCTransferLog.closeInserts true)
    · exact .stop
  · exact .stop

structure Field (m : Memory) (addr : Nat) : Prop where
  nonnull : addr ≠ 0
  aligned : addr % 8 = 0
  bound : addr + 8 < 2^64
  live : Readable m addr 8

-- Sites 0, 2 and 3 pass the constant zero for ok.
def wordAt (c : Clock) (site addr : Nat) : Code :=
  observe addr 8 fun x => word c site addr x 0

theorem wordAtSafe (v : Visible) (p : Policy) (f : Files) (clock : CanOpen c)
    (active : c.inside = true) (number : site < 2^32) (field : Field m addr) :
    Certified v p m f (wordAt c site addr)
      (textOut p f (fields 87 c site addr (scalar m addr 8) 0)) := by
  have address := field.bound
  have uint : scalar m addr 8 < 2^64 := scalarFits addr 8
  exact observeSafe (k := fun x => word c site addr x 0) field.live (fun _ => wordInserts)
    (wordSafe v p m f clock active number field.nonnull (by omega) uint (by decide))

-- Site 1 reads uint8_t ok and the pointer representation, in either order.
def reserve (reverse : Bool) (c : Clock) (addr flag : Nat) : Code :=
  if reverse then
    observe flag 1 fun ok => observe addr 8 fun x => word c 1 addr x ok
  else
    observe addr 8 fun x => observe flag 1 fun ok => word c 1 addr x ok

theorem reserveSafe (v : Visible) (p : Policy) (f : Files) (clock : CanOpen c) (reverse : Bool)
    (active : c.inside = true) (field : Field m addr) {flag : Nat}
    (nonnull : flag ≠ 0) (bound : flag + 1 < 2^64) (live : Readable m flag 1) :
    Certified v p m f (reserve reverse c addr flag)
      (textOut p f (fields 87 c 1 addr (scalar m addr 8) (scalar m flag 1))) := by
  have address := field.bound
  have uint : scalar m addr 8 < 2^64 := scalarFits addr 8
  have byte : scalar m flag 1 < 256 := scalarFits flag 1
  have main := wordSafe v p m f clock active (site := 1) (by decide) field.nonnull
    (by omega) uint (ok := scalar m flag 1) (by omega)
  rw [reserve]
  split
  · apply observeSafe live (fun _ => observeInserts fun _ => wordInserts)
    exact observeSafe field.live (fun _ => wordInserts) main
  · apply observeSafe field.live (fun _ => observeInserts fun _ => wordInserts)
    exact observeSafe live (fun _ => wordInserts) main

theorem blocked :
    let c := Clock.mk 1 3 true false
    sample c 7 0 24 = .stop ∧
    sample c 7 8 23 = .stop ∧
    sample {c with row := 0} 7 8 24 = .stop ∧
    sample {c with row := 36} 7 8 48 = .stop ∧
    image {c with opened := true} 66 8 = .stop ∧
    word {c with inside := false} 0 8 1 0 = .stop ∧
    word c 0 0 1 0 = .stop ∧
    release {c with row := 37} 1 8 24 8 = .stop ∧
    search {c with row := 0} = .stop := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- No successful observation if even one demanded byte is dead or uninitialized.
theorem missing {k : Nat → Code} {i : Nat} (within : i < n)
    (bad : initialized (m (addr+i)) = false) : ¬ Ready p (observe addr n k) m f := by
  have absent : (window m ⟨addr,n⟩).all initialized = false := by
    cases ok : (window m ⟨addr,n⟩).all initialized
    · rfl
    have live := List.all_eq_true.mp ok (m (addr+i)) (List.mem_map.mpr ⟨i, List.mem_range.mpr within, rfl⟩)
    simp [bad] at live
  rw [observe, Ready]
  rintro ⟨e, got, _⟩
  simp [evaluate, source, absent] at got

theorem missingField {i : Nat} (within : i < 8)
    (bad : initialized (m (addr+i)) = false) : ¬ Ready p (wordAt c site addr) m f :=
  missing within bad

theorem missingFlag {flag : Nat} (bad : initialized (m flag) = false) (reverse : Bool) :
    ¬ Ready p (reserve reverse c addr flag) m f := by
  have noFlag : ∀ k, ¬ Ready p (observe flag 1 k) m f :=
    fun _ => missing (i := 0) (by decide) bad
  rw [reserve]
  split
  · exact noFlag _
  · rw [observe, Ready]
    rintro ⟨e, _, next⟩
    have stable : install m (.load addr 8) e = m := by
      funext j
      simp [install, target, LocalCFrame.inside]
    rw [stable] at next
    exact noFlag _ next

run_cmd do
  checkNativeProofAxioms ``scalarFits
  checkNativeProofAxioms ``observeInserts
  checkNativeProofAxioms ``wordInserts
  checkNativeProofAxioms ``observeSafe
  checkNativeProofAxioms ``missing
  checkNativeProofAxioms ``sampleSafe
  checkNativeProofAxioms ``imageSafe
  checkNativeProofAxioms ``wordSafe
  checkNativeProofAxioms ``releaseSafe
  checkNativeProofAxioms ``searchSafe
  checkNativeProofAxioms ``wordAtSafe
  checkNativeProofAxioms ``reserveSafe
  checkNativeProofAxioms ``blocked
  checkNativeProofAxioms ``missingField
  checkNativeProofAxioms ``missingFlag

end NativeProof.LocalCImages
