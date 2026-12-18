import LocalRoute
import LocalLive
import PlainOrigin

/-!
Link a local cell to both ends of the call. Read the argument words
from the caller's cells and the saved words from the bucket operation.
A returned empty vector must have a cell even when all its bytes are zero.
-/
namespace NativeProof.LocalPorts
open LocalLive (Sample)
open LocalPlan (Row)
open LocalRoute (Origin Step)

abbrev Data := List TransferRange.Sample
abbrev Samples := List Sample

def find (xs : Samples) (site : Nat) := xs.find? (fun a => a.site == site)
def fields (xs : Samples) (site : Nat) := (find xs site).map Sample.words
def cell (xs : Samples) (site : Nat) := (find xs site).map (fun a => (a.addr, a.words))
def argument (xs : Samples) :=
  (((fields xs 1).getD []).headD 0, ((fields xs 2).getD []).headD 0)
def result (xs : Samples) := fields xs 24

def saved (ops : Data) : List Nat :=
  match ops with
  | [] => []
  | a :: _ => a.output

def value (xs : Samples) (ops : Data) : Origin → Nat
  | .key => (argument xs).1
  | .value => (argument xs).2
  | .removed => (saved ops).headD 0
  | .prior => (saved ops).getLast?.getD 0
  | .zero => 0

abbrev Port (xs : Samples) (a : TransferRange.Sample) :=
  (a.kind = 1 → cell xs 8 = some (a.src, a.input) ∧
    a.input = [(argument xs).1, (argument xs).2]) ∧
  (a.kind = 2 → cell xs 12 = some (a.src, a.input) ∧ a.input = [(argument xs).2]) ∧
  (a.kind = 3 → cell xs 25 = some (a.dst, a.output)) ∧
  (a.kind = 5 → cell xs 11 = some (a.dst, a.output))

def saveKind (r : Row) := if r.kind = 4 then 3 else 5

abbrev Reply (r : Row) (ops : Data) (xs : Samples) :=
  if r.kind = 3 ∨ r.kind = 4 then
    (ops.head?.map TransferRange.Sample.kind = some (saveKind r)) ∧
    (saved ops).length = (if r.kind = 4 then 2 else 1) ∧
    result xs = some [value xs ops .prior]
  else result xs = none

-- First occurrences of distinct C objects, ordered by site number.
-- The upper endpoint is the last site in an overlapping scope. For
-- example, previous (33) expires after the copy into v13 (35).
-- Repeated addresses and the borrowed key have their own reference
-- checks. Site 24 is observed after the return from mk_fn24.
def endpoint (r : Row) (site : Nat) : Nat :=
  match site with
  | 1 | 2 => 38
  | 3 => if r.kind = 0 ∨ r.kind = 4 then 0 else 21
  | 4 => 21
  | 5 | 6 | 7 => 7
  | 9 => 16
  | 10 | 13 | 14 => 14
  | 11 => 13
  | 15 | 16 => 16
  | 17 | 18 | 19 | 20 | 21 => 21
  | 23 | 24 => 24
  | 25 => 27
  | 27 | 28 => 28
  | 29 | 30 | 31 | 32 | 35 | 36 | 37 | 38 => 38
  | 33 => 35
  | _ => 0

abbrev Compatible (r : Row) (a b : Sample) :=
  endpoint r a.site < b.site ∨ endpoint r b.site < a.site ∨
  a.addr + a.words.length*24 ≤ b.addr ∨ b.addr + b.words.length*24 ≤ a.addr

abbrev Bound (r : Row) (f : PlainTrace.Frame) (ops : Data) (xs : Samples) :=
  fields xs 1 = some [(argument xs).1] ∧ fields xs 2 = some [(argument xs).2] ∧
  cell xs 3 = some (f.query.addr, [(argument xs).1]) ∧
  (PlainOrigin.raw f.query).2 = (argument xs).1 ∧
  (∀ a ∈ ops, Port xs a) ∧ Reply r ops xs ∧ xs.Pairwise (Compatible r)

-- Search the already checked prefix backwards. On erase there are
-- two key drops, each at the location of its own argument.
def references (seen : Samples) : List Step → Samples → Bool
  | [], [] => true
  | step :: steps, a :: rest =>
    (step.base == 0 || ((find seen step.base).map (fun x => x.addr + step.offset) == some a.addr)) &&
      references (a::seen) steps rest
  | _, _ => false

variable {r : Row} {f : PlainTrace.Frame} {ops : Data} {xs : Samples}
  {words : List Nat} {p q : Nat}

theorem object (located : cell xs p = some (q, words)) :
    ∃ x ∈ xs, x.site = p ∧ x.addr = q ∧ x.words = words := by
  unfold cell find at located
  obtain ⟨x, hit, eq⟩ := Option.map_eq_some_iff.mp located
  have same := List.find?_some hit
  exact ⟨x, List.mem_of_find?_eq_some hit, eq_of_beq same,
    (Prod.mk.inj eq).1, (Prod.mk.inj eq).2⟩

theorem returned (ok : Bound r f ops xs) (hit : r.kind = 3 ∨ r.kind = 4) :
    ∃ a, ops[0]? = some a ∧ (a.kind = 3 ∨ a.kind = 5) ∧
      a.output[if a.kind = 3 then 1 else 0]? = some (value xs ops .prior) ∧
      result xs = some [value xs ops .prior] := by
  have reply := ok.2.2.2.2.2.1
  rw [Reply, if_pos hit] at reply
  cases ops with
  | nil => cases reply.1
  | cons a ops =>
    have kind : a.kind = saveKind r := Option.some.inj reply.1
    have width : a.output.length = if r.kind = 4 then 2 else 1 := reply.2.1
    refine ⟨a,rfl,?_,?_,reply.2.2⟩
    · rw [kind, saveKind]
      split <;> decide
    · simp only [kind, saveKind, value, saved]
      generalize a.output = words at width ⊢
      by_cases erasing : r.kind = 4
      · simp only [erasing, if_true] at width ⊢
        match words with
        | [x,y] => rfl
        | [] | [_] | _::_::_::_ => simp at width
      · simp only [if_neg erasing] at width ⊢
        match words with
        | [x] => rfl
        | [] | _::_::_ => simp at width

theorem absent (ok : Bound r f ops xs) (miss : ¬ (r.kind = 3 ∨ r.kind = 4)) :
    result xs = none := by
  have reply := ok.2.2.2.2.2.1
  rwa [Reply, if_neg miss] at reply

run_cmd do
  checkNativeProofAxioms ``object
  checkNativeProofAxioms ``returned
  checkNativeProofAxioms ``absent

end NativeProof.LocalPorts
