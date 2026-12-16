import PayloadEdits
import PayloadPool

/-!
The caller owns an insertion's key and value, or a removal's query.
On return it releases the query first and then any returned descriptor.
Track descriptors themselves, so two equal strings need not share an owner.
-/
namespace NativeProof.PayloadFlow
open PayloadC (Raw)
open PayloadPool (names drain)
open PayloadEdits (Pair)
open TableReplay (Input)
open TableHeap (Data)
open GrowHeap (Heap)

structure Log where
  inside : List Raw
  caller : List Raw
  previous : Option Raw
  error : Bool
  deriving DecidableEq

def Log.releases (l : Log) := l.inside ++ l.caller

def fields (xs : List Pair) := xs.flatMap fun e => [e.1, e.2]

def edit (x : Input) (d : Data) (xs : List Pair) (pos : Option Nat) (ok : Bool) :
    List Pair × Log :=
  match pos, x.value with
  | none, none => (xs, ⟨[], [d.key], none, false⟩)
  | none, some _ =>
    if ok then (xs ++ [(d.key, d.value)], ⟨[], [], none, false⟩)
    else (xs, ⟨[d.key, d.value], [], none, true⟩)
  | some i, value =>
    let e := xs[i]?.getD ([], [])
    let before := xs.take i
    let after := xs.drop (i+1)
    match value with
    | none => (before ++ after, ⟨[e.1], [d.key, e.2], some e.2, false⟩)
    | some _ => (before ++ [(e.1, d.value)] ++ after, ⟨[d.key], [e.2], some e.2, false⟩)

-- Replay the projected caller on the raw fields. The saved field is
-- cleared before the local entry drop. Its zero vector has no release.
def zero := TableABI.pack 0 0 0

theorem cleared (pool : Heap) : PayloadC.drop pool zero = some pool := by
  have ok : TableABI.Stored pool [] zero :=
    ⟨0, 0, 0, rfl, by decide, Nat.le_refl _, by decide, Or.inl ⟨rfl, rfl⟩⟩
  rw [PayloadC.dropped ok]
  rfl

def pairDrops (e : Pair) : List Raw :=
  if DropC.program.reverseFields then [e.2, e.1] else [e.1, e.2]

theorem pair_order (pool : Heap) (k v : Raw) :
    drain pool (pairDrops (k, v)) =
      (PayloadC.drop_key pool k).bind (fun next => PayloadC.drop next v) := by
  rw [PayloadC.key, show pairDrops (k, v) = [k, v] from rfl]
  simp [drain]

-- The trace omits the second callback only after its argument has
-- been checked against the cleared descriptor. It cannot free a buffer.
theorem moved (pool : Heap) (k : Raw) :
    drain pool (pairDrops (k, zero)) = drain pool [k] := by
  rw [pair_order, PayloadC.key]
  simp [cleared, drain]

private def run (h : Nat) (pos : Option Nat) (old : Pair) (ok : Bool) (query : List Raw)
    (drops : List Raw) : DispatchC.Event Raw Raw → Option Log
  | .hash _ next => run h pos old ok query drops (next h)
  | .find i _ next => if i = h % 4 then run h pos old ok query drops (next pos) else none
  | .replace i j _ next =>
    if i = h % 4 ∧ pos = some j then run h pos old ok query drops (next old.2) else none
  | .erase i j next =>
    if i = h % 4 ∧ pos = some j then run h pos old ok query drops (next old) else none
  | .append i e next =>
    let lost := if !ok && AppendC.program.release then pairDrops e else []
    if i = h % 4 then run h pos old ok query (drops ++ lost) (next ok) else none
  | .dropKey k next => run h pos old ok query (drops ++ [k]) next
  | .dropEntry e next =>
    if e.2 = zero then run h pos old ok query (drops ++ [e.1]) next else none
  | .done (.error _) => some ⟨drops, query, none, true⟩
  | .done (.ok prev) => some ⟨drops, query ++ prev.toList, prev, false⟩

def caller (x : Input) (d : Data) (xs : List Pair) (h : Nat) (pos : Option Nat) (ok : Bool) :=
  let old := (pos.bind (xs[·]?)).getD ([], [])
  let query := if x.value.isNone then [d.key] else []
  run h pos old ok query [] (DispatchC.calls zero d.key (x.value.map (fun _ => d.value)))

theorem projected (x : Input) (d : Data) (xs : List Pair) (h : Nat) (pos : Option Nat) (ok : Bool) :
    caller x d xs h pos ok = some (edit x d xs pos ok).2 := by
  rw [caller, DispatchC.transfer]
  cases pos <;> cases hv : x.value <;> cases ok <;>
    simp [edit, hv, run, AppendC.program, pairDrops, DropC.program]

-- Exchange two elements without changing the order of intermediate
-- owners. This is the hit case of replacement.
private theorem exchange (x y : Raw) (a b : List Raw) :
    (x :: (a ++ y :: b)).Perm (y :: (a ++ x :: b)) :=
  (List.Perm.cons x List.perm_middle).trans
    ((List.Perm.swap y x _).trans (List.Perm.cons y List.perm_middle.symm))

theorem hit (x : Input) (d : Data) (left : List Pair) (e : Pair) (right : List Pair) (ok : Bool) :
    edit x d (left ++ [e] ++ right) (some left.length) ok =
    match x.value with
    | none => (left ++ right, ⟨[e.1], [d.key, e.2], some e.2, false⟩)
    | some _ => (left ++ [(e.1, d.value)] ++ right, ⟨[d.key], [e.2], some e.2, false⟩) := by
  have size : (left ++ [e]).length = left.length + 1 := by simp
  have head : (left ++ [e] ++ right)[left.length]? = some e := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have take : (left ++ [e] ++ right).take left.length = left := by rw [List.append_assoc, List.take_left]
  cases hx : x.value <;> simp only [edit, hx, head, Option.getD_some, take, List.drop_left' size]

theorem conserved (x : Input) (d : Data) (xs : List Pair) (pos : Option Nat) (ok : Bool)
    (valid : ∀ j, pos = some j → j < xs.length) :
    (PayloadInput.args x d ++ fields xs).Perm
      ((edit x d xs pos ok).2.releases ++ fields (edit x d xs pos ok).1) := by
  cases pos with
  | none =>
    cases hx : x.value with
    | none => simp [edit, hx, PayloadInput.args, Log.releases]
    | some v =>
      cases ok with
      | false => simp [edit, hx, PayloadInput.args, Log.releases]
      | true =>
        have p := List.perm_append_comm (l₁ := [d.key,d.value]) (l₂ := fields xs)
        simpa [edit, hx, PayloadInput.args, Log.releases, fields] using p
  | some j =>
    have bound := valid j rfl
    let l := xs.take j
    let e := xs[j]
    let r := xs.drop (j+1)
    have len : l.length = j := by simp [l, Nat.min_eq_left (Nat.le_of_lt bound)]
    have parts : xs = l ++ [e] ++ r := by
      rw [show l ++ [e] = xs.take (j+1) from (List.take_succ_eq_append_getElem bound).symm,
        List.take_append_drop]
    rw [parts, ← len, hit]
    cases hx : x.value with
    | none =>
      have p : (d.key :: (fields l ++ e.1 :: e.2 :: fields r)).Perm
          (e.1 :: d.key :: e.2 :: (fields l ++ fields r)) :=
        (List.Perm.cons _ List.perm_middle).trans ((List.Perm.swap _ _ _).trans
          (List.Perm.cons _ (List.Perm.cons _ List.perm_middle)))
      simpa [PayloadInput.args, hx, Log.releases, fields] using p
    | some v =>
      have p := List.Perm.cons d.key (exchange d.value e.2 (fields l ++ [e.1]) (fields r))
      simpa [PayloadInput.args, hx, Log.releases, fields] using p

run_cmd do
  checkNativeProofAxioms ``cleared
  checkNativeProofAxioms ``pair_order
  checkNativeProofAxioms ``moved
  checkNativeProofAxioms ``projected
  checkNativeProofAxioms ``hit
  checkNativeProofAxioms ``conserved

end NativeProof.PayloadFlow
