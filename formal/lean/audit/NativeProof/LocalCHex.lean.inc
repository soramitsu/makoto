import LocalCMove
import LocalCPrint

/-!
A C fragment for transfer_hex. The automatic non-escaping prefix of buf
is kept as initialized char cells. A store must extend it in order and fit
the declared array. The static alphabet has a final zero. Reading p[i]
is an actual lvalue conversion in the shared byte map, once per statement.
The private stream and scratch storage are distinct from the argument.
-/
namespace NativeProof.LocalCHex
open LocalCFrame (Byte Memory Visible evaluate install)
open LocalCEvaluation (Tree Eval Inserts Ready Policy Files put)
open LocalStdioEffects (write)
open LocalCMove (Readable)

inductive Index where
  | shift (count : Nat)
  | mask (bits : Nat)
  deriving DecidableEq

structure Assignment where
  dst : Nat
  src : Nat
  select : Index
  deriving DecidableEq

structure Body where
  first : Assignment
  second : Assignment
  deriving DecidableEq

def body : Body := ⟨⟨0,0,.shift 4⟩, ⟨1,0,.mask 15⟩⟩

def alphabet : List Nat := [48,49,50,51,52,53,54,55,56,57,97,98,99,100,101,102,0]
def capacity : Nat := 2 * 48 * 8 + 1
abbrev Buffer := List Nat
abbrev Code := Tree Unit

def subscript (op : Index) (b : Byte) : Nat :=
  match op with
  | .shift k => b.val >>> k
  | .mask m => b.val &&& m

-- Integer promotion precedes the shift or bitwise and. An out-of-bounds
-- subscript, invalid shift or unrepresentable positive char stops execution.
def store (a : Assignment) (i : Nat) (b : Byte) (xs : Buffer) : Option Buffer := do
  if let .shift k := a.select then guard (k < 32)
  let digit ← alphabet[subscript a.select b]?
  let dst := 2*i+a.dst
  guard (digit < 128 && dst == xs.length && dst < capacity)
  return xs ++ [digit]

def fromPointer (p : Nat) (next : Byte → Code) : Code :=
  .probe (.load p 1) fun e =>
    match e.result with
    | .bytes [b] => next b
    | _ => .stop

def statement (a : Assignment) (addr i : Nat) (buf : Buffer) (next : Buffer → Code) : Code :=
  fromPointer (addr + (i+a.src)) fun b =>
    match store a i b buf with
    | some ys => next ys
    | none => .stop

def stringData (n : Nat) (buf : Buffer) : List Nat :=
  if n = 0 then [45] else (buf ++ [0]).takeWhile (· != 0)

def finish (n : Nat) (buf : Buffer) : Code :=
  if 2*n = buf.length ∧ 2*n < capacity then
    .log 4 (.puts (stringData n buf)) (some 0) none true (fun _ => .done ())
  else .stop

-- Remaining iterations, followed by the terminating store and fputs.
def loop (code : Body) (addr n : Nat) : Nat → Nat → Buffer → Code
  | 0, _, buf => finish n buf
  | left+1, i, buf =>
    statement code.first addr i buf fun ys =>
    statement code.second addr i ys fun zs =>
    loop code addr n left (i+1) zs

def execute (code : Body) (addr n : Nat) : Code :=
  if addr ≠ 0 ∧ addr+n < 2^64 ∧ n ≤ 48*8 then loop code addr n n 0 [] else .stop

abbrev hex := execute body

def digit (i : Nat) := if i < 10 then 48+i else 87+i
def high (b : Byte) := digit (b.val / 16)
def low (b : Byte) := digit (b.val % 16)
def encode (xs : List Byte) := xs.flatMap fun b => [high b, low b]

theorem byteIndices (b : Byte) :
    (subscript (.shift 4) b = b.val / 16 ∧ subscript (.mask 15) b = b.val % 16) ∧
    alphabet[subscript (.shift 4) b]? = some (high b) ∧
    alphabet[subscript (.mask 15) b]? = some (low b) ∧
    (0 < high b ∧ high b < 128) ∧ (0 < low b ∧ low b < 128) := by
  have pow : (2:Nat)^4 = 16 := by decide
  have upper : subscript (.shift 4) b = b.val / 16 := by
    simp [subscript, Nat.shiftRight_eq_div_pow, pow]
  have lower : subscript (.mask 15) b = b.val % 16 := by
    simpa [subscript] using (Nat.and_two_pow_sub_one_eq_mod b.val 4)
  have table : ∀ j : Fin 16, alphabet[j.val]? = some (digit j.val) ∧
      0 < digit j.val ∧ digit j.val < 128 := by decide +kernel
  have hi := table ⟨b.val / 16, by omega⟩
  have lo := table ⟨b.val % 16, by omega⟩
  rw [upper, lower]
  exact ⟨⟨rfl,rfl⟩, hi.1, lo.1, hi.2, lo.2⟩

variable {p : Policy} {m : Memory} {v : Visible} {f g : Files}
  {addr n i : Nat} {xs : Buffer}

theorem stores (b : Byte) (bounds : i < 48*8) (width : xs.length = 2*i) :
    store body.first i b xs = some (xs ++ [high b]) ∧
    store body.second i b (xs ++ [high b]) = some (xs ++ [high b, low b]) := by
  obtain ⟨_, hi, lo, x, y⟩ := byteIndices b
  have a : 2*i < capacity := by unfold capacity; omega
  have c : 2*i+1 < capacity := by unfold capacity; omega
  simp [store, body, hi, lo, width, x.2, y.2, a, c, guard]

private theorem statementInserts {a : Assignment} {k : Buffer → Code}
    (tail : ∀ ys, Inserts v (.done ()) (k ys)) :
    Inserts v (.done ()) (statement a addr i xs k) := by
  apply Inserts.probe (by rfl)
  intro e
  split
  · dsimp only
    split
    · apply tail
    · exact .stop
  · exact .stop

theorem loopInserts (code : Body) (addr n left i : Nat) (xs : Buffer) :
    Inserts v (.done ()) (loop code addr n left i xs) := by
  induction left generalizing i xs with
  | zero =>
    rw [loop, finish]
    split
    · exact .log (by decide) (fun _ => .done)
    · exact .stop
  | succ left ih =>
    rw [loop]
    exact statementInserts fun _ => statementInserts fun _ => ih _ _

theorem inserted (addr n : Nat) : Inserts v (.done ()) (hex addr n) := by
  unfold hex execute
  split
  · apply loopInserts
  · exact .stop

private theorem loadByte {q : Nat} {b : Byte} {k : Byte → Code}
    (live : m q = .byte b) (next : Eval p (k b) m f () m g []) :
    Eval p (fromPointer q k) m f () m g [] := by
  let e : LocalCFrame.Effect := ⟨[b], [], .bytes [b]⟩
  have got : evaluate m (.load q 1) = some e := by
    simp [evaluate, LocalCFrame.source, LocalCFrame.target, LocalCFrame.legal,
      LocalCFrame.window, LocalCFrame.initialized, LocalCFrame.plan, e, LocalCFrame.value, live]
  have stable : install m (.load q 1) e = m := by
    funext j
    simp [install, LocalCFrame.target, LocalCFrame.inside]
  apply Eval.probe got
  rw [stable]
  exact next

def Text (xs : Buffer) : Prop := ∀ x ∈ xs, 0 < x ∧ x < 128

theorem terminated (nonempty : n ≠ 0) (ok : Text xs) :
    stringData n xs = xs := by
  simp only [stringData, if_neg nonempty]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := ok x (by simp)
    have tail : Text xs := fun y hy => ok y (by simp [hy])
    simp [Nat.ne_of_gt head.1, ih tail]

def emit (p : Policy) (f : Files) (xs : Buffer) : Files :=
  put f 4 (write true p (f 4) xs)

theorem completed (p : Policy) (m : Memory) (f : Files)
    (bound : n ≤ 48*8) (width : xs.length = 2*n) (ok : Text xs) :
    Eval p (finish n xs) m f () m (emit p f (if n = 0 then [45] else xs)) [] := by
  have cap : 2*n < capacity := by unfold capacity; omega
  rw [finish, if_pos ⟨width.symm, cap⟩]
  by_cases empty : n = 0
  · rw [if_pos empty, stringData, if_pos empty]
    exact LocalCPrint.successPuts p m f 4 (by simp) (by decide)
  · rw [if_neg empty, terminated empty ok]
    apply LocalCPrint.successPuts
    · intro x hx
      have := ok x hx
      omega
    · omega

-- Readable is a bytewise property of the actual argument, without a
-- supplied execution, candidate output, or Python-computed loop trace.
def snapshot (m : Memory) (addr : Nat) : Nat → List Byte
  | 0 => []
  | k+1 => LocalCFrame.value (m addr) :: snapshot m (addr+1) k

theorem loopEval (p : Policy) (f : Files) (left : Nat)
    (size : i + left = n) (bound : n ≤ 48*8)
    (width : xs.length = 2*i) (ok : Text xs) (read : Readable m (addr+i) left) :
    Eval p (loop body addr n left i xs) m f () m
      (emit p f (if n = 0 then [45] else xs ++ encode (snapshot m (addr+i) left))) [] := by
  induction left generalizing i xs with
  | zero =>
    have h : n = i := by omega
    subst n
    simpa only [loop, snapshot, encode, List.flatMap_nil, List.append_nil]
      using completed p m f bound width ok
  | succ left ih =>
    obtain ⟨b, hit⟩ := read 0 (by omega)
    simp only [Nat.add_zero] at hit
    obtain ⟨hi, lo⟩ := stores b (by omega) width
    have tail : Readable m (addr+(i+1)) left := by
      intro j hj
      rw [show addr+(i+1)+j = addr+i+(j+1) by omega]
      exact read (j+1) (by omega)
    have more : Text (xs ++ [high b, low b]) := by
      intro z hz
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | rfl | rfl
      · exact ok z h
      · exact (byteIndices b).2.2.2.1
      · exact (byteIndices b).2.2.2.2
    have next := ih (i := i+1) (by omega) (by simp [width]; omega) more tail
    rw [loop, statement]
    apply loadByte hit
    rw [hi]
    dsimp only
    rw [statement]
    apply loadByte hit
    rw [lo]
    simpa only [snapshot, hit, LocalCFrame.value, encode, List.flatMap_cons,
      List.append_assoc, Nat.add_assoc] using next

theorem run (p : Policy) (f : Files) (nonnull : addr ≠ 0) (limit : addr+n < 2^64)
    (bound : n ≤ 48*8) (read : Readable m addr n) :
    Eval p (hex addr n) m f () m
      (emit p f (if n = 0 then [45] else encode (snapshot m addr n))) [] := by
  rw [hex, execute, if_pos ⟨nonnull, limit, bound⟩]
  simpa only [List.nil_append, Nat.add_zero] using
    (loopEval (xs := []) (i := 0) (addr := addr) p f n (by omega) bound rfl (by simp [Text]) read)

theorem safe (addr n : Nat) (m : Memory) (f : Files) (nonnull : addr ≠ 0)
    (limit : addr+n < 2^64) (bound : n ≤ 48*8) (read : Readable m addr n) :
    Ready p (hex addr n) m f :=
  LocalCEvaluation.necessary (inserted (v := fun _ => true) addr n) (run p f nonnull limit bound read)

-- No byte is loaded for an empty argument. A failed conversion in the
-- first iteration cannot be hidden by a subsequent successful check.
theorem invalid (n : Nat) (p : Policy) (m : Memory) (f : Files)
    (missing : ∀ b, m addr ≠ .byte b) : ¬ Ready p (hex addr (n+1)) m f := by
  unfold hex execute
  split
  · rw [loop, statement, fromPointer, Ready]
    rintro ⟨e, got, _⟩
    obtain ⟨b, live⟩ := (LocalCFrame.accesses got).2.2.1 addr
      (by simp [LocalCFrame.inside, LocalCFrame.source, body])
    exact missing b live
  · simp [Ready]

theorem controls :
    store body.first 0 255 [] = some [102] ∧
    store body.second 0 255 [102] = some [102,102] ∧
    store body.second 0 255 [] = none ∧
    store ⟨0,0,.shift 32⟩ 0 0 [] = none ∧
    store ⟨0,0,.mask 255⟩ 0 255 [] = none ∧
    stringData 0 [] = [45] ∧ stringData 1 [0,102] = [] := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``loopEval
  checkNativeProofAxioms ``run
  checkNativeProofAxioms ``safe
  checkNativeProofAxioms ``invalid
  checkNativeProofAxioms ``controls
  checkNativeProofAxioms ``byteIndices
  checkNativeProofAxioms ``stores
  checkNativeProofAxioms ``loopInserts
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``terminated
  checkNativeProofAxioms ``completed

end NativeProof.LocalCHex
