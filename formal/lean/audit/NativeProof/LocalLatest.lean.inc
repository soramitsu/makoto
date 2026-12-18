import LocalIdentity

/-!
The lifetime serial of every empty vector is zero. To distinguish two
empty values, tie each saved descriptor to the last successful write
for the same key in the Core replay. Indices below start at zero.
-/
namespace NativeProof.LocalLatest
open ArenaTrace (Groups)
open TransferOrigin (Stream locate)
open LocalPlan (plan Row)
open LocalPorts (Samples result)
open LocalIdentity (address)
open TableReplay (inputs reports Input Report)

def key (i : Nat) := inputs[i]?.map Input.key
def value (i : Nat) := inputs[i]?.bind Input.value
def previous (i : Nat) := reports[i]?.bind Report.previous

abbrev Latest (n i : Nat) :=
  i < n ∧ key i = key n ∧ (key n).isSome = true ∧
  reports[i]?.map Report.error = some false ∧ (value i).isSome = true ∧
  value i = previous n ∧
  ∀ k ∈ List.range n, i < k → key k = key n → reports[k]?.map Report.error ≠ some false

theorem unique {n i j : Nat} (a : Latest n i) (b : Latest n j) : i = j := by
  obtain ⟨hi,ki,_,si,_,_,ai⟩ := a
  obtain ⟨hj,kj,_,sj,_,_,bj⟩ := b
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (ai j (List.mem_range.mpr hj) h kj sj)
  · exact h
  · exact False.elim (bj i (List.mem_range.mpr hi) h ki si)

def source (calls : Groups) (ts : Stream) (n : Nat) : Option Nat := do
  let a ← ts[n]?.bind List.head?
  let x ← locate calls ts n (address a)
  return x.call

def matchesKey (calls : Groups) (ts : Stream) (n : Nat) : Bool :=
  match plan[n]? with
  | none => false
  | some r =>
    if r.kind = 3 ∨ r.kind = 4 then
      match source calls ts n with
      | none => false
      | some i => decide (Latest n i)
    else (previous n).isNone

def check (calls : Groups) (ts : Stream) :=
  (List.range plan.length).all (matchesKey calls ts)

variable {calls : Groups} {ts : Stream} {ls : List Samples}
  {n i j d : Nat} {r : Row} {ops : LocalPorts.Data} {a : TransferRange.Sample}

theorem latest (ok : check calls ts = true) (row : plan[n]? = some r)
    (hit : r.kind = 3 ∨ r.kind = 4) (data : ts[n]? = some ops) (first : ops[0]? = some a)
    (origin : locate calls ts n (address a) = some ⟨i,j,d⟩) : Latest n i := by
  have lt := (List.getElem?_eq_some_iff.mp row).1
  have found := List.all_eq_true.mp ok n (List.mem_range.mpr lt)
  have head : ops.head? = some a := by rw [List.head?_eq_getElem?, first]
  have sourceAt : source calls ts n = some i := by simp [source, data, head, origin]
  simpa only [matchesKey, row, if_pos hit, sourceAt, decide_eq_true_eq] using found

-- Couple every byte, including the 24 zero bytes of a present empty
-- result, to the unique successful source call selected by the key.
def Verified (calls : Groups) (ts : Stream) (ls : List Samples) : Prop :=
  ∀ n r, plan[n]? = some r → (r.kind = 3 ∨ r.kind = 4) →
    ∃ ops xs a i j v, ts[n]? = some ops ∧ ops[0]? = some a ∧ ls[n]? = some xs ∧
      result xs = some [v] ∧ Latest n i ∧ (∀ k, Latest n k → i = k) ∧
      ∀ b : Nat, b < 24 → ∃ d, locate calls ts n (address a+b) = some ⟨i,j,d⟩

theorem verify (received : LocalIdentity.Verified calls ts ls)
    (ok : check calls ts = true) : Verified calls ts ls := by
  intro n r row hit
  obtain ⟨_,_,ops,xs,a,v,_,data,samples,_,first,_,_,answer,_,journey⟩ :=
    received n r row hit
  obtain ⟨i,j,_,_,_,_,_,_,_,fromCall⟩ := journey
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,route,_⟩ := fromCall
  have origin := route 0 (by decide)
  rw [Nat.add_zero] at origin
  have last := latest ok row hit data first origin
  exact ⟨ops,xs,a,i,j,v,data,first,samples,answer,last,fun _ => unique last,
    fun b hb => ⟨_,route b hb⟩⟩

-- Redirect only the save operand. In call 22 the first and third
-- entries each have a zero value. Call 16 uses two nonzero owners.
def change (ts : Stream) (n : Nat) (f : Nat → Nat) : Stream :=
  match ts[n]? with
  | some (a :: rest) => ts.set n ({ a with src := f a.src } :: rest)
  | _ => ts

def controls (calls : Groups) (ts : Stream) : Bool :=
  let zero := change ts 21 (fun p => p-96)
  let other := change ts 15 (fun p => p+96)
  source calls ts 21 == some 17 && source calls zero 21 == some 15 &&
    LocalIdentity.agrees calls zero 21 && !matchesKey calls zero 21 &&
    source calls ts 15 == some 7 && source calls other 15 == some 11 &&
    !LocalIdentity.agrees calls other 15 && !matchesKey calls other 15

run_cmd do
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``latest
  checkNativeProofAxioms ``verify

end NativeProof.LocalLatest
