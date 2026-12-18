import LocalCImages

/-!
The by-value inputs of local_guard, local_limit and lookup_predicate
are evaluated before entry. lookup_compare also performs two ordinary
range loads, preserving the libc comparison result. Channel 4 represents
transfer.log and 5 represents lookup.log. The environment supplies live,
distinct streams, journal capacity and successful underlying I/O. The
row, event counter and open states are by-value inputs as in the move
wrapper. The final cleanup explicitly bypasses local_limit logging.
-/
namespace NativeProof.LocalCGuardLog
open LocalCFrame (Memory Visible Effect evaluate install)
open LocalCEvaluation (Tree Eval Inserts Ready Policy Files put)
open LocalCTransferLog (Clock)
open LocalCImages (CanOpen textOut fields)
open LocalStdioForward (Piece)
open LocalCPrint (output positive Allowed limit checkedStep)
open LocalStdioEffects (write)

abbrev Code := Tree Int

structure Returned (v : Visible) (p : Policy) (m : Memory) (f : Files) (x : Int)
    (code : Code) (out : Files) : Prop where
  inserted : Inserts v (.done x) code
  ready : Ready p code m f
  run : Eval p code m f x m out []

def issue (d : Nat) (ps : List Piece) (k : Code) : Code :=
  .log d (.formatted ps) (some (output ps).length) (some (output ps)) true (positive k)

def newline (k : Code) : Code :=
  .log 4 (.putc 10) (some 10) none true fun ans =>
    match ans with
    | .value _ => k
    | .success => .stop

def transfer (c : Clock) (ps : List Piece) (k : Code) : Code :=
  if c.opened = false ∧ c.row ≠ 0 ∧ c.row ≤ 35+1
    then issue 4 ps (newline k)
    else .stop

def send (p : Policy) (f : Files) (d : Nat) (ps : List Piece) : Files :=
  put f d (write true p (f d) (output ps))

variable {c : Clock} {v : Visible} {p : Policy} {m : Memory} {f g : Files} {x : Int}
  {k : Code} {ps : List Piece} {d site left right n index : Nat}

private theorem done : Returned v p m f x (.done x) f := ⟨.done, True.intro, .done⟩

private theorem issueStep (priv : 4 ≤ d) (nonempty : ps ≠ [])
    (allowed : ∀ y ∈ ps, Allowed y) (fits : limit ps < 4096)
    (more : Returned v p m (send p f d ps) x k g) :
    Returned v p m f x (issue d ps k) g := by
  refine ⟨.log priv ?_, LocalCPrint.readyPositive nonempty allowed fits more.ready, ?_⟩
  · intro ans
    cases ans with
    | success => exact .stop
    | value n =>
      rw [positive]
      split
      · exact more.inserted
      · exact .stop
  · obtain ⟨bytes, lo, hi⟩ := LocalCPrint.format allowed
    have pos := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr nonempty) lo
    apply Eval.log (checkedStep p (f d) (.formatted bytes (Nat.lt_of_le_of_lt hi fits)))
    rw [positive, if_pos pos]
    exact more.run

private theorem transferStep (clock : CanOpen c) (nonempty : ps ≠ [])
    (allowed : ∀ y ∈ ps, Allowed y) (fits : limit ps < 4096)
    (more : Returned v p m (textOut p f ps) x k g) :
    Returned v p m f x (transfer c ps k) g := by
  rw [transfer, if_pos ⟨clock.closed, Nat.ne_of_gt clock.rowLo, clock.rowHi⟩]
  apply issueStep (Nat.le_refl _) nonempty allowed fits
  refine ⟨.log (Nat.le_refl _) ?_, ?_, ?_⟩
  · intro ans
    cases ans with
    | success => exact .stop
    | value => exact more.inserted
  · exact LocalCPrint.readyLog (.putc 10) more.ready
  · exact .log (checkedStep p ((send p f 4 ps) 4) (.putc 10)) more.run

def guardParts (c : Clock) (site : Nat) (taken : Int) : List Piece :=
  [.text [71,32], .decimal c.row, .text [32], .decimal c.tick, .text [32], .decimal site,
   .text [32], .decimal taken]

def localGuard (c : Clock) (site : Nat) (taken : Int) : Code :=
  if c.row ≠ 0 ∧ c.row ≤ 35 ∧ (taken = 0 ∨ taken = 1)
    then transfer c (guardParts c site taken) (.done taken)
    else .stop

def localLimit (c : Clock) (site left right : Nat) (taken : Int) : Code :=
  if c.row ≤ 35 then
    if c.row ≠ 0 ∧ (taken = 0 ∨ taken = 1)
      then transfer c (fields 68 c site left right taken.toNat) (.done taken)
      else .stop
  else .done taken

theorem guardSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (clock : CanOpen c)
    (row : c.row ≤ 35) (number : site < 2^32) (truth : x = 0 ∨ x = 1) :
    Returned v p m f x (localGuard c site x) (textOut p f (guardParts c site x)) := by
  have count := clock.count
  rw [localGuard, if_pos ⟨Nat.ne_of_gt clock.rowLo, row, truth⟩]
  apply transferStep clock (by simp [guardParts])
  · simp [guardParts, Allowed]
    omega
  · change 85 < 4096
    decide
  · exact done

theorem limitSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (clock : CanOpen c)
    (row : c.row ≤ 35) (number : site < 2^32) (l : left < 2^64) (r : right < 2^64)
    (truth : x = 0 ∨ x = 1) :
    Returned v p m f x (localLimit c site left right x)
      (textOut p f (fields 68 c site left right x.toNat)) := by
  have count := clock.count
  rw [localLimit, if_pos row, if_pos ⟨Nat.ne_of_gt clock.rowLo, truth⟩]
  apply transferStep clock (by simp [fields])
  · simp [fields, Allowed]
    omega
  · change 127 < 4096
    decide
  · exact done

theorem cleanup (v : Visible) (p : Policy) (m : Memory) (f : Files)
    (past : 35 < c.row) (site left right : Nat) (x : Int) :
    Returned v p m f x (localLimit c site left right x) f := by
  rw [localLimit, if_neg (Nat.not_le_of_lt past)]
  exact done

structure Lookup (c : Clock) (live : Bool) : Prop where
  clock : CanOpen c
  row : c.row ≤ 35
  outside : c.inside = false
  opened : live = true

def marker (c : Clock) (tag : Int) : List Piece :=
  [.text [85,32], .decimal c.row, .text [32], .decimal c.tick, .text [32], .char tag]

def lead (c : Clock) (tag : Int) : List Piece :=
  [.char tag, .text [32], .decimal c.row, .text [32], .decimal c.tick]

def lookupSite (c : Clock) (live : Bool) (tag : Int) (k : Code) : Code :=
  if c.inside = false ∧ c.row ≠ 0 ∧ c.row ≤ 35 ∧ live = true then
    transfer c (marker c tag) (issue 5 (lead c tag) k)
  else .stop

def marked (p : Policy) (f : Files) (c : Clock) (tag : Int) : Files :=
  send p (textOut p f (marker c tag)) 5 (lead c tag)

variable {live : Bool} {tag : Int}

private theorem lookupStep (ok : Lookup c live)
    (more : Returned v p m (marked p f c tag) x k g) :
    Returned v p m f x (lookupSite c live tag k) g := by
  have row := ok.row
  have count := ok.clock.count
  rw [lookupSite, if_pos ⟨ok.outside, Nat.ne_of_gt ok.clock.rowLo, row, ok.opened⟩]
  apply transferStep ok.clock (by simp [marker])
  · simp [marker, Allowed]
    omega
  · change 45 < 4096
    decide
  apply issueStep (by decide) (by simp [lead])
  · simp [lead, Allowed]
    omega
  · change 43 < 4096
    decide
  · exact more

def predicateParts (index site stored query : Nat) (truth : Int) : List Piece :=
  [.text [32], .decimal index, .text [32], .decimal site, .text [32], .decimal stored,
   .text [32], .decimal query, .text [32], .decimal truth, .text [10]]

def lookupPredicate (c : Clock) (live : Bool) (index site stored query : Nat) (truth : Int) : Code :=
  if index < 8 ∧ 1 ≤ site ∧ site ≤ 3 then
    if stored ≤ 8 ∧ query ≤ 8 ∧ (truth = 0 ∨ truth = 1) then
      lookupSite c live 80 (issue 5 (predicateParts index site stored query truth) (.done truth))
    else .stop
  else .stop

theorem predicateSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (ok : Lookup c live)
    (args : LocalCTest.predicateOK site index left right = true) (truth : x = 0 ∨ x = 1) :
    Returned v p m f x (lookupPredicate c live index site left right x)
      (send p (marked p f c 80) 5 (predicateParts index site left right x)) := by
  obtain ⟨i, lo, hi, l, r⟩ := of_decide_eq_true args
  rw [lookupPredicate, if_pos ⟨i, lo, hi⟩, if_pos ⟨l, r, truth⟩]
  apply lookupStep ok
  apply issueStep (by decide) (by simp [predicateParts])
  · simp [predicateParts, Allowed]
    omega
  · change 106 < 4096
    decide
  · exact done

def compareParts (left right n : Nat) (rc : Int) : List Piece :=
  [.text [32], .decimal left, .text [32], .decimal right, .text [32], .decimal n,
   .text [32], .decimal (if rc = 0 then 2 else 1), .text [10]]

def compareResult (c : Clock) (live : Bool) (left right n : Nat) (rc : Int) : Code :=
  lookupSite c live 67 (issue 5 (compareParts left right n rc) (.done rc))

theorem resultSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (ok : Lookup c live)
    (l : left < 2^64) (r : right < 2^64) (size : n ≤ 8) (rc : Int) :
    Returned v p m f rc (compareResult c live left right n rc)
      (send p (marked p f c 67) 5 (compareParts left right n rc)) := by
  apply lookupStep ok
  apply issueStep (by decide) (by simp [compareParts])
  · simp [compareParts, Allowed]
    split <;> omega
  · change 85 < 4096
    decide
  · exact done

open LocalCFrame (Byte permit window plan)
open LocalCLibrary (data image)
open LocalMemoryEffects (bytesCompare)
open LocalCTest (bytes compareOK)

abbrev Difference := UInt8 → UInt8 → Int

def result (delta : Difference) (a b : Effect) : Int := bytesCompare delta (data a) (data b)

def loads (delta : Difference) (left right n : Nat) (k : Int → Code) : Code :=
  .access (.load left n) fun a =>
  .access (.load right n) fun b => k (result delta a b)

def original (delta : Difference) (left right n : Nat) : Code :=
  loads delta left right n .done

def lookupCompare (c : Clock) (live : Bool) (delta : Difference) (left right n : Nat) : Code :=
  if compareOK left right n
    then loads delta left right n (compareResult c live left right n)
    else .stop

def effect (m : Memory) (addr n : Nat) := plan (.load addr n) (window m ⟨addr,n⟩)

private theorem loaded {addr : Nat} {xs : List Byte} (read : bytes v m addr n = some xs) :
    permit v .program (.load addr n) = true ∧
    evaluate m (.load addr n) = some (effect m addr n) ∧ (effect m addr n).reads = xs := by
  unfold bytes at read
  split at read
  · rename_i valid
    obtain ⟨visible, live⟩ := Bool.and_eq_true_iff.mp valid
    cases read
    refine ⟨Bool.and_eq_true_iff.mpr ⟨visible, rfl⟩, ?_, rfl⟩
    simp [effect, evaluate, LocalCFrame.source, LocalCFrame.target, LocalCFrame.legal, plan, live]
    simp [window]
  · contradiction

private theorem unchanged (m : Memory) (addr n : Nat) (e : Effect) :
    install m (.load addr n) e = m := by
  funext i
  simp [install, LocalCFrame.inside, LocalCFrame.target]

private theorem recover (e : Effect) : (data e).map UInt8.toFin = e.reads := by
  have back : (UInt8.toFin ∘ (fun b : Byte => UInt8.ofNat b.val)) = id := by
    funext b
    exact Fin.ext (UInt8.toNat_ofNat_of_lt' b.isLt)
  rw [data, List.map_map, back, List.map_id]

theorem zero (delta : Difference) (nonzero : ∀ a b, a ≠ b → delta a b ≠ 0) (a b : Effect) :
    result delta a b = 0 ↔ a.reads = b.reads := by
  rw [result, LocalMemoryEffects.comparison_zero delta nonzero]
  constructor
  · intro same
    rw [← recover a, same, recover]
  · intro same
    rw [data, data, same]

variable {xs ys : List Byte}

-- Relate the caller's equality test to the sign-independent library
-- convention. The exact signed value is retained by lookupCompare.
theorem truth (delta : Difference) (nonzero : ∀ a b, a ≠ b → delta a b ≠ 0)
    (lhs : bytes v m left n = some xs) (rhs : bytes v m right n = some ys) :
    let rc := result delta (effect m left n) (effect m right n)
    (LocalCTest.memcmp left right n).val v m = some (decide (rc ≠ 0)) := by
  have same := zero delta nonzero (effect m left n) (effect m right n)
  rw [(loaded lhs).2.2, (loaded rhs).2.2] at same
  simp [LocalCTest.memcmp, LocalCTest.Read.val_seq, LocalCTest.fetch,
    LocalCTest.Read.val, lhs, rhs, same, ne_eq]
  by_cases eq : xs = ys <;> simp [eq]

theorem compared (p : Policy) (f : Files) (ok : Lookup c live) (delta : Difference)
    (args : compareOK left right n = true) (l : left+n < 2^64) (r : right+n < 2^64)
    (lhs : bytes v m left n = some xs) (rhs : bytes v m right n = some ys) :
    let a := effect m left n
    let b := effect m right n
    let rc := result delta a b
    let raw := original delta left right n
    let code := lookupCompare c live delta left right n
    let events := [LocalCEvaluation.Event.access (.load left n) a, .access (.load right n) b]
    let out := send p (marked p f c 67) 5 (compareParts left right n rc)
    Inserts v raw code ∧ Ready p code m f ∧
    Eval p raw m f rc m f events ∧ Eval p code m f rc m out events ∧
    LocalMemoryEffects.rawCompare (image m) left right n delta = some (image m, rc) ∧
    LocalMemoryEffects.lookupCompare (image m) left right n delta true =
      .done (image m) rc (.comparison left right n (if rc = 0 then 2 else 1)) := by
  obtain ⟨pubL, gotL, _⟩ := loaded lhs
  obtain ⟨pubR, gotR, _⟩ := loaded rhs
  obtain ⟨lo, ro, pos, size⟩ := of_decide_eq_true args
  have allowed : LocalMemoryEffects.compareAllowed left right n = true :=
    decide_eq_true ⟨lo, ro, Nat.ne_of_gt pos, size⟩
  have finish := resultSafe v p m f ok (left := left) (right := right) (by omega) (by omega) size
  dsimp only
  rw [lookupCompare, if_pos args]
  have added : Inserts v (original delta left right n)
      (loads delta left right n (compareResult c live left right n)) :=
    .access pubL fun _ => .access pubR fun _ => (finish _).inserted
  have run : Eval p (loads delta left right n (compareResult c live left right n)) m f
      (result delta (effect m left n) (effect m right n)) m
      (send p (marked p f c 67) 5 (compareParts left right n
        (result delta (effect m left n) (effect m right n))))
      [.access (.load left n) (effect m left n), .access (.load right n) (effect m right n)] := by
    apply Eval.access gotL
    rw [unchanged]
    apply Eval.access gotR
    rw [unchanged]
    exact (finish _).run
  refine ⟨added, LocalCEvaluation.necessary added run, ?_, run,
    LocalCLibrary.compare gotL gotR allowed delta⟩
  apply Eval.access gotL
  rw [unchanged]
  apply Eval.access gotR
  rw [unchanged]
  exact .done

run_cmd do
  checkNativeProofAxioms ``guardSafe
  checkNativeProofAxioms ``limitSafe
  checkNativeProofAxioms ``cleanup
  checkNativeProofAxioms ``predicateSafe
  checkNativeProofAxioms ``resultSafe
  checkNativeProofAxioms ``zero
  checkNativeProofAxioms ``truth
  checkNativeProofAxioms ``compared

end NativeProof.LocalCGuardLog
