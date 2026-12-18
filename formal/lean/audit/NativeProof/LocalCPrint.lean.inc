import LocalCExtension
import Init.Data.Nat.ToString

/-!
Construct output steps from the C success conventions. A formatted call
uses the same bytes on the copied argument list. A successful fputs
provides a nonnegative integer, with no required count. The block case
includes the zero-size bypass. The 4096-byte limit is per readback.
The side conditions external to the library semantics (live destination,
space for the journal, descriptor checks and successful system calls)
are represented by the final true argument to checked.
-/
namespace NativeProof.LocalCPrint
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Policy Tree Ready Eval Files Inserts put)
open LocalStdioEffects (Stream write)
open LocalStdioForward (Call Answer render library payload bypass prepare plain checked)

inductive Returns : Call → Option Nat → Option (List Nat) → List Nat → Answer → Prop where
  | formatted {parts bs} (bytes : render parts = some bs) (fits : bs.length < 4096) :
      Returns (.formatted parts) (some bs.length) (some bs) bs (.value bs.length)
  | puts {bs} (rc : Nat) (text : ∀ b ∈ bs, 0 < b ∧ b < 256) (fits : bs.length ≤ 4096) :
      Returns (.puts bs) (some rc) none bs .success
  | putc (c : Int) :
      Returns (.putc c) (some (c % 256).toNat) none [(c % 256).toNat] (.value (c % 256).toNat)
  | block {w n bs} (width : List.length bs = w*n)
      (bytes : ∀ b ∈ bs, b < 256) (fits : bs.length ≤ 4096) :
      Returns (.block w n bs) (some (if w == 0 || n == 0 then 0 else n)) none bs
        (.value (if w == 0 || n == 0 then 0 else n))

variable {α : Type} {c : Call} {rc : Option Nat} {copy : Option (List Nat)}
  {bs : List Nat} {ans : Answer} {p : Policy} {m : Memory} {f : Files}
  {d : Nat} {k : Answer → Tree α}

private theorem putsPayload (text : ∀ b ∈ bs, 0 < b ∧ b < 256) :
    payload (.puts bs) = some bs := by
  change (if bs.all (fun b => 0 < b && b < 256) then some bs else none) = some bs
  simp [List.all_eq_true]
  exact text

theorem outcomes (ret : Returns c rc copy bs ans) :
    library c rc = some (bs, ans) ∧ prepare c copy = some bs ∧ bs.length ≤ 4096 := by
  cases ret with
  | formatted bytes fits =>
    simp [library, prepare, payload, bytes, fits, Nat.le_of_lt fits, pure, bind]
  | puts rc text fits =>
    simp [library, prepare, putsPayload text, fits, pure, bind]
  | putc => simp [library, prepare, payload, pure, bind]
  | @block w n _ width bytes fits =>
    have cap : w*n ≤ 256*1024 := by omega
    have valid : bs.all (· < 256) = true := by simpa using bytes
    have stored : payload (.block w n bs) = some bs := by simp [payload, width, valid]
    simp [library, prepare, stored, cap, bypass, pure, bind, fits]

def after (p : Policy) (s : Stream) (c : Call) (bs : List Nat) :=
  if bypass c then s else write true p s bs

theorem checkedStep (p : Policy) (s : Stream) (ret : Returns c rc copy bs ans) :
    checked p s c rc copy true =
      .done (after p s c bs) ans (if bypass c then none else some bs) := by
  obtain ⟨lib, prep, fits⟩ := outcomes ret
  rw [checked, prep, lib]
  simp [after, (LocalStdioEffects.position p s bs).2.2, fits]
  split <;> rfl

theorem readyLog (ret : Returns c rc copy bs ans)
    (rest : Ready p (k ans) m (put f d (after p (f d) c bs))) :
    Ready p (.log d c rc copy true k) m f := by
  rw [Ready]
  exact ⟨_, _, _, checkedStep p (f d) ret, rest⟩

theorem readyForward (ret : Returns c rc copy bs ans)
    (rest : Ready p (k ans) m (put f d (after p (f d) c bs))) :
    Ready p (.forward d c rc copy true k) m f := by
  rw [Ready]
  exact ⟨_, _, _, checkedStep p (f d) ret, rest⟩

theorem readyPuts (text : ∀ b ∈ bs, 0 < b ∧ b < 256) (bound : bs.length ≤ 4096)
    (rest : Ready p (k .success) m (put f d (write true p (f d) bs))) :
    Ready p (.log d (.puts bs) (some 0) none true k) m f :=
  readyLog (.puts 0 text bound) rest

theorem donePuts (p : Policy) (m : Memory) (f : Files) (d : Nat)
    (text : ∀ b ∈ bs, 0 < b ∧ b < 256) (bound : bs.length ≤ 4096) :
    Ready p (.log d (.puts bs) (some 0) none true (fun _ => .done ())) m f :=
  readyPuts text bound True.intro

theorem successPuts (p : Policy) (m : Memory) (f : Files) (d : Nat)
    (text : ∀ b ∈ bs, 0 < b ∧ b < 256) (bound : bs.length ≤ 4096) :
    Eval p (.log d (.puts bs) (some 0) none true (fun _ => .done ())) m f ()
      m (put f d (write true p (f d) bs)) [] :=
  .log (checkedStep p (f d) (.puts 0 text bound)) .done

theorem readyFormatted {parts} (bytes : render parts = some bs) (fits : bs.length < 4096)
    (rest : Ready p (k (.value bs.length)) m (put f d (write true p (f d) bs))) :
    Ready p (.log d (.formatted parts) (some bs.length) (some bs) true k) m f :=
  readyLog (.formatted bytes fits) rest

theorem decimalBound {n : Nat} (small : n < 2^64) :
    (toString (Int.ofNat n)).toList.length ≤ 20 := by
  change n.repr.toList.length ≤ 20
  exact (Nat.length_repr_le_iff (by decide)).mpr (Nat.lt_trans small (by decide))

theorem decimalPos (n : Nat) : 0 < (toString (Int.ofNat n)).toList.length := by
  change 0 < n.repr.toList.length
  exact Nat.length_repr_pos

-- A certificate for the format fragments used by positive-count CHECKs.
-- Empty literal fragments can be omitted. The more general readyFormatted
-- rule also handles a zero return value.
open LocalStdioForward (Piece)

def Allowed : Piece → Prop
  | .text xs => 0 < xs.length ∧ ∀ b ∈ xs, 0 < b ∧ b < 256
  | .decimal n => 0 ≤ n ∧ n < 2^64
  | .char _ => True
  | .unsupported => False

def chunk : Piece → List Nat
  | .text xs => xs
  | .decimal n => (toString n).toList.map Char.toNat
  | .char c => [(c % 256).toNat]
  | .unsupported => []

def width : Piece → Nat
  | .text xs => xs.length
  | .decimal _ => 20
  | .char _ => 1
  | .unsupported => 0

def output (ps : List Piece) := ps.flatMap chunk
def limit (ps : List Piece) := (ps.map width).sum

private theorem part {x : Piece} (ok : Allowed x) :
    0 < (chunk x).length ∧ (chunk x).length ≤ width x := by
  cases x with
  | text => exact ⟨ok.1, Nat.le_refl _⟩
  | decimal n =>
    simp only [Allowed] at ok
    cases n with
    | negSucc => omega
    | ofNat v =>
      simp only [chunk, width, List.length_map]
      change 0 ≤ (v : Int) ∧ (v : Int) < 2^64 at ok
      exact ⟨decimalPos v, decimalBound (by omega)⟩
  | char => exact ⟨Nat.zero_lt_succ _, Nat.le_refl _⟩
  | unsupported => exact False.elim ok

theorem format {ps : List Piece} (valid : ∀ x ∈ ps, Allowed x) :
    render ps = some (output ps) ∧ ps.length ≤ (output ps).length ∧
    (output ps).length ≤ limit ps := by
  induction ps with
  | nil => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons x xs ih =>
    have head := valid x (by simp)
    obtain ⟨emit, lo, hi⟩ := ih (fun y hy => valid y (List.mem_cons_of_mem x hy))
    have upper : limit (x :: xs) = width x + limit xs := by simp [limit]
    have append : output (x :: xs) = chunk x ++ output xs := by simp [output]
    rw [append, upper, List.length_cons, List.length_append]
    obtain ⟨pos, bound⟩ := part head
    refine ⟨?_, by omega, by omega⟩
    cases x with
    | text data =>
      change (do let bs ← payload (.puts data); return bs ++ (← render xs)) = _
      simp [putsPayload head.2, emit, chunk]
    | char | decimal => simp [render, emit, chunk]
    | unsupported => exact False.elim head

theorem readyPrint {ps : List Piece} (valid : ∀ x ∈ ps, Allowed x)
    (small : limit ps < 4096)
    (rest : Ready p (k (.value (output ps).length)) m (put f d (write true p (f d) (output ps)))) :
    Ready p (.log d (.formatted ps) (some (output ps).length) (some (output ps)) true k) m f :=
  readyFormatted (format valid).1 (Nat.lt_of_le_of_lt (format valid).2.2 small) rest

def positive (next : Tree α) : Answer → Tree α
  | .value n => if 0 < n then next else .stop
  | .success => .stop

theorem readyPositive {ps : List Piece} {next : Tree α} (nonempty : ps ≠ [])
    (valid : ∀ x ∈ ps, Allowed x) (small : limit ps < 4096)
    (rest : Ready p next m (put f d (write true p (f d) (output ps)))) :
    Ready p (.log d (.formatted ps) (some (output ps).length) (some (output ps)) true
      (positive next)) m f := by
  apply readyPrint valid small
  have pos := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr nonempty) (format valid).2.1
  simpa only [positive, if_pos pos] using rest

-- Execute a public send and its wrapper, including the buffering relation.
-- The return value (or successful fputs class) is visible to the caller.
theorem forwarding {g : Files} (v : Visible) (p : Policy) (m : Memory) (pub : d < 4)
    (streams : LocalCEvaluation.matchesFiles f g) (ret : Returns c rc copy bs ans) :
    let raw := Tree.send d c rc Tree.done
    let measured := Tree.forward d c rc copy true Tree.done
    let sent := put g d (after p (g d) c bs)
    Inserts v raw measured ∧ Ready p measured m g ∧
    Eval p measured m g ans m sent [.output d c ans] ∧
    ∃ out, Eval p raw m f ans m out [.output d c ans] ∧
      LocalCEvaluation.matchesFiles out sent := by
  have got := checkedStep p (g d) ret
  refine ⟨.forward pub (fun _ => .done), readyForward ret True.intro, .forward got .done, ?_⟩
  have read : checked p (LocalStdioEffects.flush (f d)) c rc copy true =
      .done (after p (g d) c bs) ans (if bypass c then none else some bs) := by
    rw [streams d pub]
    exact got
  obtain ⟨out, _, _, ordinary, same, _⟩ := LocalStdioForward.forwarded read
  refine ⟨_, .send ordinary .done, ?_⟩
  intro i hi
  by_cases eq : i = d
  · simp [put, eq, same]
  · simp [put, eq, streams i hi]

theorem rejected (p : Policy) (m : Memory) (f : Files) (d : Nat) :
    let k : Answer → Tree Unit := fun _ => .done ()
    (¬ Ready p (.log d (.puts [65,0,66]) (some 0) none true k) m f) ∧
    (¬ Ready p (.log d (.putc 10) (some 9) none true k) m f) ∧
    (¬ Ready p (.log d (.formatted [.char 65]) (some 1) (some [66]) true k) m f) ∧
    (¬ Ready p (.forward d (.puts [65]) (some 1) none false k) m f) ∧
    (¬ Ready p (.log d (.formatted []) (some 0) (some []) true (positive (.done ()))) m f) := by
  have nul : checked p (f d) (.puts [65,0,66]) (some 0) none true = .blocked := by rfl
  have wrong : checked p (f d) (.putc 10) (some 9) none true = .failed := by rfl
  have changed : checked p (f d) (.formatted [.char 65]) (some 1) (some [66]) true =
      .stopped (write true p (f d) [65]) := by
    have prep : prepare (.formatted [.char 65]) (some [66]) = some [66] := rfl
    have lib : library (.formatted [.char 65]) (some 1) = some ([65], .value 1) := rfl
    rw [checked, prep, lib]
    have read := (LocalStdioEffects.position p (f d) [65]).2.2
    simp only [List.length_cons, List.length_nil] at read
    simp [bypass, read]
  have late : checked p (f d) (.puts [65]) (some 1) none false =
      .stopped (write true p (f d) [65]) := by simp [checked, prepare, library,
        putsPayload (bs := [65]) (by simp), bypass]
  have empty := checkedStep p (f d) (Returns.formatted (parts := []) (bs := []) rfl (by decide))
  simp only [List.length_nil] at empty
  simp [Ready, nul, wrong, changed, late, empty, positive]

run_cmd do
  checkNativeProofAxioms ``outcomes
  checkNativeProofAxioms ``checkedStep
  checkNativeProofAxioms ``readyLog
  checkNativeProofAxioms ``readyForward
  checkNativeProofAxioms ``readyPuts
  checkNativeProofAxioms ``donePuts
  checkNativeProofAxioms ``successPuts
  checkNativeProofAxioms ``readyFormatted
  checkNativeProofAxioms ``decimalBound
  checkNativeProofAxioms ``decimalPos
  checkNativeProofAxioms ``format
  checkNativeProofAxioms ``readyPrint
  checkNativeProofAxioms ``readyPositive
  checkNativeProofAxioms ``forwarding
  checkNativeProofAxioms ``rejected

end NativeProof.LocalCPrint
