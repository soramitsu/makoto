import PlainPlan
import ArenaFields

/-!
All observations here use the original three-word vector. A key load
reports the descriptor address, its contents, the reached index and
the byte returned by the C accessor. No observation supplies an owner
number. Resolve each expected owner in the same process, after the
argument grants and before the table can grow or drop an entry.
-/
namespace NativeProof.PlainTrace
open Arena (Block State Event Good run)
open PlainPlan (Use Row)
open ArenaTrace (Groups)
open PayloadFixture (bank)

structure Cell where
  addr : Nat
  ptr : Nat
  len : Nat
  cap : Nat
  deriving DecidableEq, Repr

inductive Sample where
  | probe (ptr len cap entry : Nat) (key : Cell)
  | read (key : Cell) (offset : Nat) (byte : Int)
  deriving DecidableEq, Repr

structure Frame where
  table : Nat
  query : Cell
  selected : Cell
  ticks : List Nat
  data : List Sample
  deriving DecidableEq, Repr

abbrev Range (s : State) (owner ptr size : Nat) :=
  ∃ b ∈ s.live, b.serial = owner ∧ b.base = ptr ∧ b.size = size

-- Empty vectors are all-zero in this fixture. The general ABI also
-- permits a sentinel address, as covered in PlainLayout.
abbrev Key (s : State) (owner : Nat) (d : Cell) :=
  if owner = 0 then d.ptr = 0 ∧ d.len = 0 ∧ d.cap = 0
  else Range s owner d.ptr d.cap ∧ d.len = d.cap ∧ (bank owner).map List.length = some d.cap

abbrev Stack (s : State) (addr width : Nat) :=
  0 < addr ∧ addr % 8 = 0 ∧ addr + width ≤ 2^64 ∧
  ∀ b ∈ s.live, addr + width ≤ b.base ∨ b.base + b.size ≤ addr

abbrev Header (s : State) (r : Row) (f : Frame) :=
  r.slot < 4 ∧ f.selected.addr = f.table + 24 * r.slot ∧
  f.selected.len = r.len ∧ f.selected.cap = r.cap ∧ r.len ≤ r.cap ∧
  (if r.buffer = 0 then f.selected.ptr = 0 ∧ r.cap = 0
   else Range s r.buffer f.selected.ptr (r.cap * 48))

abbrev AtEntry (r : Row) (f : Frame) (i : Nat) (d : Cell) :=
  i < r.len ∧ d.addr = f.selected.ptr + i * 48

abbrev Operand (r : Row) (f : Frame) (i : Option Nat) (p : Nat) (d : Cell) :=
  match i with
  | none => p = r.query ∧ d = f.query
  | some j => AtEntry r f j d

abbrev Byte (s : State) (p j : Nat) (d : Cell) (value : Int) :=
  Key s p d ∧ p ≠ 0 ∧ j < d.len ∧ ProvenanceReads.byte (0, p, j) = some value

def test (s : State) (r : Row) (f : Frame) : Use → Sample → Bool
  | .probe i p, .probe ptr len cap j d =>
    decide (i = j ∧ ptr = f.selected.ptr ∧ len = r.len ∧ cap = r.cap ∧
      AtEntry r f i d ∧ Key s p d)
  | .read pos p i value, .read d j actual =>
    let source := match pos with
      | none => decide (p = r.query ∧ d = f.query)
      | some k => decide (AtEntry r f k d)
    source && decide (i = j ∧ value = actual ∧ Byte s p i d value)
  | _, _ => false

def charge : Event → Option (Nat × Nat)
  | .grant b => some (b.serial, b.size)
  | .free _ => none

abbrev Checked (s : State) (r : Row) (f : Frame) :=
  Stack s f.table 96 ∧ Stack s f.query.addr 24 ∧
  (f.table + 96 ≤ f.query.addr ∨ f.query.addr + 24 ≤ f.table) ∧
  Header s r f ∧ Key s r.query f.query ∧
  f.ticks = List.replicate (1 + f.data.length) r.purchases.length ∧
  r.uses.length = f.data.length ∧ ∀ pair ∈ r.uses.zip f.data, test s r f pair.1 pair.2 = true

def check (s : State) : List Row → Groups → List Frame → Bool
  | [], [], [] => true
  | r :: rs, es :: calls, f :: fs =>
    let grants := es.take r.purchases.length
    decide (grants.map charge = r.purchases.map some) &&
    match run s grants with
    | none => false
    | some current =>
      decide (Checked current r f) &&
      match run current (es.drop r.purchases.length) with
      | none => false
      | some next => check next rs calls fs
  | _, _, _ => false

variable {s : State} {r : Row} {f : Frame} {d : Cell}
  {rows : List Row} {calls : Groups} {fs : List Frame} {k : Nat}

theorem reached (ok : Good s) (accepted : check s rows calls fs = true)
    (target : rows[k]? = some r) :
    ∃ es f mid, calls[k]? = some es ∧ fs[k]? = some f ∧
      (es.take r.purchases.length).map charge = r.purchases.map some ∧
      run s ((calls.take k).flatten ++ es.take r.purchases.length) = some mid ∧
      Good mid ∧ Checked mid r f := by
  induction rows generalizing s k calls fs with
  | nil => simp at target
  | cons a rows ih =>
    cases calls with
    | nil => simp [check] at accepted
    | cons es calls =>
      cases fs with
      | nil => simp [check] at accepted
      | cons g fs =>
        rw [check, Bool.and_eq_true] at accepted
        obtain ⟨before, rest⟩ := accepted
        cases first : run s (es.take a.purchases.length) with
        | none => simp [first] at rest
        | some mid =>
          simp only [first, Bool.and_eq_true, decide_eq_true_eq] at rest
          have good := Arena.safe ok first
          cases k with
          | zero =>
            cases Option.some.inj target
            exact ⟨es, g, mid, rfl, rfl, of_decide_eq_true before, first, good, rest.1⟩
          | succ k =>
            cases later : run mid (es.drop a.purchases.length) with
            | none => simp [later] at rest
            | some next =>
              have tail : check next rows calls fs = true := by simpa only [later] using rest.2
              obtain ⟨events, sample, state, pos, atFrame, bought, ran, safe, used⟩ :=
                ih (Arena.safe good later) tail target
              refine ⟨events, sample, state, pos, atFrame, bought, ?_, safe, used⟩
              have whole : run s es = some next := by
                rw [← List.take_append_drop a.purchases.length es, Arena.append,
                  first, Option.bind_some, later]
              rw [List.take_succ_cons, List.flatten_cons, List.append_assoc, Arena.append,
                whole, Option.bind_some, ran]

theorem paired {u : Use} (row : Checked s r f) (expected : r.uses[k]? = some u) :
    ∃ sample, f.data[k]? = some sample ∧ test s r f u sample = true := by
  obtain ⟨_, _, _, _, _, _, length, all⟩ := row
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp expected
  have inside : k < f.data.length := length ▸ lt
  have pair : (r.uses.zip f.data)[k]? = some (u, f.data[k]) := by
    have hit : k < (r.uses.zip f.data).length := by rw [List.length_zip]; omega
    rw [List.getElem?_eq_getElem hit, List.getElem_zip, eq]
  exact ⟨_, List.getElem?_eq_getElem inside, all _ (List.mem_of_getElem? pair)⟩

theorem located {i : Nat} (ok : Good s) (header : Header s r f) (entry : AtEntry r f i d) :
    ∃ b ∈ s.live, b.serial = r.buffer ∧ b.size = r.cap * 48 ∧
      ArenaLifetime.access s b (i*48) 48 = some d.addr ∧ d.addr + 48 ≤ 2^64 := by
  obtain ⟨_, _, _, _, room, used⟩ := header
  obtain ⟨lt, atCell⟩ := entry
  split at used
  · omega
  obtain ⟨b, live, serial, ptr, size⟩ := used
  have fits := (ok.checked _ live).1.2.2.2
  refine ⟨b, live, serial, size, ?_, by omega⟩
  have off : i * 48 + 48 ≤ b.size := by omega
  simp [ArenaLifetime.access, live, off, ptr, atCell]

run_cmd do
  checkNativeProofAxioms ``reached
  checkNativeProofAxioms ``paired
  checkNativeProofAxioms ``located

end NativeProof.PlainTrace
