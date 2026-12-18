/- Public-function correctness for the decoded byte and scratch-buffer fragment.
   Frame arguments are the consecutive initial local values used by execute.
   The bound witnesses termination. Any other successful depth must agree. -/
import CorePrograms
import SourceRefinement

namespace Windows.Source

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def invoke (p : Program) (i : Nat) (args : List Value) (w : World) (fuel : Nat) :
    Option (Nat × World) := do
  let fn ← p.functions[i]?.join
  guard (args.length ≤ fn.localCount)
  let frame := args.map some ++ List.replicate (fn.localCount - args.length) none
  execute p fuel fn.body frame w

structure Call (p : Program) (i : Nat) (args : List Value) (w : World)
    (result : Nat) (final : World) : Prop where
  terminates : invoke p i args w 128 = some (result, final)
  unique : ∀ fuel r after, invoke p i args w fuel = some (r, after) → r = result ∧ after = final

private theorem invoke_extends {p : Program} {i : Nat} {args : List Value} {w : World}
    {m n : Nat} (le : m ≤ n) :
    ExtendsResult (invoke p i args w m) (invoke p i args w n) := by
  unfold invoke
  exact .bind (.refl _) fun _ => .bind (.refl _) fun _ => execute_extends p le _ _ _

private theorem call_of_run {p : Program} {i : Nat} {args : List Value} {w : World}
    {result : Nat} {final : World} (run : invoke p i args w 128 = some (result, final)) :
    Call p i args w result final := by
  exact ⟨run, fun _ _ _ other => Prod.mk.inj
    (ExtendsResult.unique (run := invoke p i args w) invoke_extends other run)⟩

def BoundaryCorrect (p : Program) (i : Nat) : Prop :=
  ∀ (w : World) (code : Nat), code = 255 ∨ code = 256 →
    Call p i [.num code] w (if code = 255 then 0 else 77) w

theorem octet_boundary : BoundaryCorrect octetSource 5 := by
  rintro w code (rfl | rfl) <;> exact call_of_run rfl

def AccumulateCorrect (p : Program) (i : Nat) : Prop :=
  ∀ (w : World) (x y : Fin 256), Call p i [.num x.val, .num y.val] w ((x.val + y.val) % 256) w

theorem workspace_accumulate : AccumulateCorrect workspaceSource 5 :=
  fun _ _ _ => call_of_run rfl

-- The concrete check, load and store steps reduce to this lookup. A
-- successful lookup requires both a real buffer and an in-bounds offset.
private def locate (heap : Heap) (i k : Nat) : Option (Nat × List Nat × Nat) := do
  let bytes ← heap[i]?
  guard (k < bytes.length)
  return (i, bytes, k)

private theorem locate_eq {heap : Heap} {i k : Nat} {bytes : List Nat}
    (h : heap[i]? = some bytes) (bound : k < bytes.length) :
    locate heap i k = some (i, bytes, k) := by simp [locate, h, guard, bound]

local macro "advance" : tactic =>
  `(tactic| refine Option.bind_eq_some_iff.mpr ⟨_, rfl, ?_⟩)

local macro "checkOrStore " h:term : tactic =>
  `(tactic| (rw [execute]
             refine Option.bind_eq_some_iff.mpr ⟨_, $h, ?_⟩
             dsimp only
             advance))

local macro "loadByte " h:term " from " e:term : tactic =>
  `(tactic| (rw [execute]
             refine Option.bind_eq_some_iff.mpr ⟨_, Option.bind_eq_some_iff.mpr ⟨_, $h,
               Option.bind_eq_some_iff.mpr ⟨_, $e, rfl⟩⟩, ?_⟩
             advance))

local macro "enterFunction" : tactic =>
  `(tactic| (apply call_of_run
             unfold invoke
             advance
             advance
             dsimp only))

-- Expose the first locals once so later reborrows don't repeatedly
-- reduce nested List.set operations on the entire frame.
local macro "reduceFrame" : tactic =>
  `(tactic| simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ,
      List.replicate_succ, List.replicate_zero, Nat.reduceSub, Nat.reduceAdd])

-- Quantify over unrelated heap entries, both distinct buffer identities
-- in either order, and all initial tails. The exact final heap strengthens
-- the postconditions with preservation of every other byte.
def DifferenceCorrect (p : Program) (i : Nat) : Prop :=
  ∀ (w : World) (l r : Nat) (x y : Fin 256) (a b : List Nat),
    l ≠ r → w.heap[l]? = some (0 :: a) → w.heap[r]? = some (0 :: b) →
    a.length = 3 → b.length = 2 →
    Call p i [.buffer l, .buffer r, .num x.val, .num y.val] w
      ((x.val + 256 - y.val) % 256)
      {w with heap := (w.heap.set l (x.val :: a)).set r (y.val :: b)}

theorem pair_difference : DifferenceCorrect pairSource 5 := by
  intro w l r x y a b d hl hr _ _
  have hl' := (List.getElem?_eq_some_iff.mp hl).choose
  have hr' := (List.getElem?_eq_some_iff.mp hr).choose
  have writeLeft := locate_eq (k := 0) hl (by simp)
  have writeRight := locate_eq (k := 0) (show (w.heap.set l (x.val :: a))[r]? = some (0 :: b) from
    (List.getElem?_set_ne d).trans hr) (by simp)
  let post := (w.heap.set l (x.val :: a)).set r (y.val :: b)
  have la : post[l]? = some (x.val :: a) :=
    (List.getElem?_set_ne (Ne.symm d)).trans (List.getElem?_set_self hl')
  have rb : post[r]? = some (y.val :: b) :=
    List.getElem?_set_self (by simpa using hr')
  have readLeft := locate_eq (k := 0) la (by simp)
  have readRight := locate_eq (k := 0) rb (by simp)
  enterFunction
  iterate 2 checkOrStore writeLeft
  iterate 2 checkOrStore writeRight
  checkOrStore readLeft
  loadByte readLeft from rfl
  checkOrStore readRight
  loadByte readRight from rfl
  rfl

/-- Total from the sealed workspace contract. The recursive reference
    receives the snapshot after the write at n, before visiting n - 1. -/
def visitTotal (bytes : List Nat) : Nat → Nat
  | 0 => (bytes[0]?.getD 0 + 1) % 256
  | n+1 => ((bytes[n+1]?.getD 0 + visitTotal (bytes.set (n+1) (n+2)) n) % 256 + (n+2)) % 256

/-- Each visit contributes exactly the original and replacement bytes.
    In particular, the recursive snapshot cannot forget an original byte. -/
theorem visitTotal_sum {n : Nat} {bytes : List Nat} (bound : n < bytes.length) :
    visitTotal bytes n =
      ((bytes.take (n+1)).sum + (List.range' 1 (n+1)).sum) % 256 := by
  induction n generalizing bytes with
  | zero =>
    rw [visitTotal, List.getElem?_eq_getElem bound, List.take_succ_eq_append_getElem bound]
    simp
  | succ n ih =>
    rw [visitTotal, List.getElem?_eq_getElem bound,
      ih (bytes := bytes.set (n+1) (n+2)) (by simp; omega),
      List.take_set_of_le (Nat.le_refl _),
      List.take_succ_eq_append_getElem bound, List.range'_concat (n := n+1),
      List.sum_append, List.sum_append, Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

def visited (bytes : List Nat) (n : Nat) : List Nat :=
  List.range' 1 (n+1) ++ bytes.drop (n+1)

def VisitCorrect (p : Program) (i : Nat) : Prop :=
  ∀ (w : World) (id n : Nat) (bytes : List Nat),
    w.heap[id]? = some bytes → n < bytes.length → n < 8 →
    Call p i [.buffer id, .num n] w (visitTotal bytes n) {w with heap := w.heap.set id (visited bytes n)}

theorem visited_prefix {bytes : List Nat} {n i : Nat} (h : i ≤ n) :
    (visited bytes n)[i]? = some (i+1) := by
  unfold visited
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_range' (by omega)]
  simp [Nat.add_comm]

theorem visited_tail {bytes : List Nat} {n i : Nat} (h : n < i) :
    (visited bytes n)[i]? = bytes[i]? := by
  unfold visited
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
  simp only [List.length_range', Nat.add_sub_of_le h]

private theorem visited_len {bytes : List Nat} {n : Nat} (h : n < bytes.length) :
    (visited bytes n).length = bytes.length := by
  simp [visited, Nat.add_sub_of_le h]

private theorem visited_succ {bytes : List Nat} {n : Nat} (h : n+1 < bytes.length) :
    visited (bytes.set (n+1) (n+2)) n = visited bytes (n+1) := by
  unfold visited
  rw [List.drop_eq_getElem_cons (show n+1 < (bytes.set (n+1) (n+2)).length by simpa),
      List.drop_set_of_lt (Nat.lt_succ_self (n+1)), List.getElem_set_self,
      List.range'_concat (n := n+1)]
  simp [Nat.add_comm 1, Nat.add_assoc]

-- A step descends ten statements before reborrowing. Eighteen more
-- suffice for the base case and for each non-recursive continuation.
private theorem visitRun (w : World) (id n : Nat) (bytes : List Nat)
    (buf : w.heap[id]? = some bytes) (bound : n < bytes.length) (small : n < 8) :
    invoke workspaceSource 6 [.buffer id, .num n] w (10 * n + 18) =
      some (visitTotal bytes n, {w with heap := w.heap.set id (visited bytes n)}) := by
  induction n generalizing w bytes with
  | zero =>
    have addr := locate_eq buf bound
    have mem := List.getElem?_eq_getElem bound
    have hid := (List.getElem?_eq_some_iff.mp buf).choose
    have written := locate_eq (k := 0)
      (List.getElem?_set_self (a := bytes.set 0 1) hid) (by simpa)
    unfold invoke
    advance
    advance
    dsimp only
    checkOrStore addr
    loadByte addr from mem
    checkOrStore addr
    iterate 2
      rw [execute]
      advance
      advance
    checkOrStore addr
    reduceFrame
    rw [execute]
    advance
    advance
    rw [execute]
    advance
    simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    checkOrStore written
    loadByte written from List.getElem?_set_self bound
    rw [visitTotal, mem]
    have final : visited bytes 0 = bytes.set 0 1 := by
      unfold visited
      cases bytes <;> first | rfl | contradiction
    rw [final]
    rfl
  | succ n ih =>
    have addr := locate_eq buf bound
    have mem := List.getElem?_eq_getElem bound
    have hid := (List.getElem?_eq_some_iff.mp buf).choose
    unfold invoke
    advance
    advance
    dsimp only
    checkOrStore addr
    loadByte addr from mem
    checkOrStore addr
    rw [execute]
    refine Option.bind_eq_some_iff.mpr ⟨.num (n+1), ?_, ?_⟩
    · exact if_pos (show n+1 < 256 by omega)
    advance
    rw [execute]
    advance
    advance
    rw [Nat.mod_eq_of_lt (show n + 1 + 1 < 256 by omega)]
    checkOrStore addr
    reduceFrame
    rw [execute]
    advance
    advance
    rw [execute]
    advance
    simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, List.cons_append, List.nil_append]
    rw [execute]
    advance
    advance
    rw [execute]
    advance
    advance
    advance
    -- The recursive call reborrows the same slot under a smaller depth.
    let changed := bytes.set (n+1) (n+2)
    let updated := {w with heap := w.heap.set id changed}
    have recRun := ih updated changed (List.getElem?_set_self hid)
      (by simp [changed]; omega) (by omega)
    refine Option.bind_eq_some_iff.mpr ⟨_, recRun, ?_⟩
    dsimp only
    advance
    have take : (w.heap.set id (visited bytes (n+1))).take w.heap.length =
        w.heap.set id (visited bytes (n+1)) := List.take_of_length_le (by simp)
    simp only [updated, changed, List.set_set, visited_succ bound, List.length_set, take]
    rw [execute]
    advance
    advance
    simp only [List.set_cons_zero, List.set_cons_succ]
    rw [execute]
    iterate 4 advance
    dsimp only
    advance
    -- The recursive store preserves byte n+1. It is loaded after returning.
    have written := locate_eq (k := n+1)
      (List.getElem?_set_self (a := visited bytes (n+1)) hid)
      (by rw [visited_len bound]; exact bound)
    simp only [List.take_length]
    checkOrStore written
    loadByte written from visited_prefix (Nat.le_refl (n+1))
    rw [execute]
    iterate 4 advance
    dsimp only
    advance
    simp only [List.set_cons_zero, List.set_cons_succ, List.take_length]
    rw [visitTotal, mem]
    rfl

theorem workspace_visit : VisitCorrect workspaceSource 6 := by
  intro w id n bytes buf bound small
  apply call_of_run
  exact invoke_extends (by omega : 10 * n + 18 ≤ 128) (visitRun w id n bytes buf bound small)

namespace Controls

private def replaceBody (p : Program) (i n : Nat) (body : List Stmt) : Program :=
  {p with functions := p.functions.set i (some ⟨n, body⟩)}

private def initial : World := ⟨[], [], 0⟩

-- Getting the wrapped successor right is insufficient for the EOF case.
example : ¬BoundaryCorrect (replaceBody octetSource 5 1 [.ret (.lit 0)]) 5 := by
  intro h
  have bad := (h initial 256 (.inr rfl)).terminates
  exact (by decide : 0 ≠ 77) (Prod.mk.inj (Option.some.inj bad)).1

-- Checked addition can agree on the scratch entry's small operands.
-- The public domain includes inputs whose sum wraps.
example : ¬AccumulateCorrect (replaceBody workspaceSource 5 3
    [.bind 2 (.binary .add8 (.copy 0) (.copy 1)), .ret (.copy 2)]) 5 := by
  intro h
  have bad := (h initial 255 1).terminates
  contradiction

-- Removing both writes still gives the correct return value, even on
-- wraparound. It violates the caller-visible mutation postcondition.
private def noWrites := replaceBody pairSource 5 5
  [.bind 4 (.binary .subWrap8 (.copy 2) (.copy 3)), .ret (.copy 4)]

example : evaluate noWrites [0, 1] = some (255, ⟨[], [], 2⟩) := by cbv

example : ¬DifferenceCorrect noWrites 5 := by
  intro h
  have bad := (h ⟨[], [[0, 7, 8], [6], [0, 1, 2, 3]], 0⟩ 2 0 0 1
    [1, 2, 3] [7, 8] (by decide) rfl rfl rfl rfl).terminates
  have changed := congrArg World.heap (Prod.mk.inj (Option.some.inj bad)).2
  exact (by decide : [[0, 7, 8], [6], [0, 1, 2, 3]] ≠ [[1, 7, 8], [6], [0, 1, 2, 3]]) changed

-- Keep the recursive writes but omit the prior byte in each accumulation.
-- The private entry uses zero scratch and can never detect that change.
private def omitPrior : Program :=
  let change := fun s => match s with
    | Stmt.call 14 5 _ => Stmt.bind 14 (.use (.copy 13))
    | s => s
  let branch := fun s => match s with
    | Stmt.branch c yes no => Stmt.branch c yes (no.map change)
    | s => s
  let fns := workspaceSource.functions
  {workspaceSource with functions := fns.set 6 (fns[6]?.join.map fun fn =>
    {fn with body := fn.body.map branch})}

example : evaluate omitPrior [] = some (36, initial) := by cbv

example : ¬VisitCorrect omitPrior 6 := by
  intro h
  have bad := (h ⟨[], [[255, 254, 7, 99]], 0⟩ 0 2 [255, 254, 7, 99] rfl
    (by decide) (by decide)).terminates
  cbv at bad
  exact (by decide : 5 ≠ 10) (Prod.mk.inj (Option.some.inj bad)).1

end Controls

end Windows.Source
