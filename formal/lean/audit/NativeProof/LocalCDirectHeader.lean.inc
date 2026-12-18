import LocalCDirectSplice
import LocalCInterleave
import LocalCStored

/-!
The two conversions of cap or v0 in a header_word statement are
distinct. The address argument needs no pointee bytes. The value
argument loads through its own converted pointer. Only site 1 also
reads the byte ok. The statement follows an eight-byte write.
-/
namespace NativeProof.LocalCDirectHeader
open LocalCFrame (Memory Visible Action Effect evaluate install window inside)
open LocalCEvaluation (Inserts Ready Eval Policy Files chain)
open LocalCMove (Readable Public)
open LocalCImages (Code Field CanOpen Certified observe observeInserts observeSafe
  scalar scalarFits word wordSafe wordInserts)
open LocalCStored (Site number state Address Writes Argument emitted)
open LocalCTransferLog (Clock)
open LocalCInterleave (Values put ordered legal)
open LocalCDirect (raw measured headers headerUnit headerLibrary)
open LocalCSource (atLine)

def assignment : Site → String
  | .capacity => "    *cap = next;"
  | .pointer .. =>
    "        ((*v0)).ptr = mk_vec_grow(((*v0)).ptr, ((*v0)).len, &((*v0)).cap, UINT64_C(1), sizeof(mk_s6), _Alignof(mk_s6), &ok);"
  | .increment => "        ((*v0)).len += 1;"
  | .decrement => "        ((*v0)).len -= 1;"

def statement (s : Site) : String :=
  let indent := if number s = 0 then "    " else "        "
  let args := match s with
    | .capacity => "cap, *cap, 0"
    | .pointer .. => "&v0->ptr, (uintptr_t)v0->ptr, ok"
    | _ => "&v0->len, v0->len, 0"
  indent ++ "header_word(" ++ toString (number s) ++ ", " ++ args ++ "); /* header observation */"

def sources (s : Site) : Prop :=
  let lines := match s with
    | .capacity => (101,112)
    | .pointer .. => (1262,1309)
    | .increment => (1276,1327)
    | .decrement => (1341,1413)
  atLine raw lines.1 [assignment s] ∧
  atLine measured lines.2 [assignment s, statement s] ∧ headers = headerUnit

theorem locations (s : Site) : sources s := by
  cases s <;> try exact ⟨rfl, rfl, headerLibrary⟩
  exact (show sources (.pointer false 0) from ⟨rfl, rfl, headerLibrary⟩)

def offset : Site → Nat
  | .capacity | .pointer .. => 0
  | _ => 8

inductive Op where
  | address
  | pointer
  | field
  | flag
  deriving DecidableEq

def labels : List Op := [.address,.pointer,.field,.flag]
def needs : Op → List Op
  | .field => [.pointer]
  | _ => []

-- On three sites the flag operand is an integer constant.
def request (s : Site) (slot : Nat) (w : Values Op) (i : Op)
    (k : Nat → Code) : Code :=
  match i with
  | .address | .pointer => observe slot 8 k
  | .field => observe (w .pointer + offset s) 8 k
  | .flag => match s with
    | .pointer _ flag => observe flag 1 k
    | _ => k 0

def arguments (s : Site) (c : Clock) (slot : Nat) : List Op → Values Op → Code
  | [], w => word c (number s) (w .address + offset s) (w .field) (w .flag)
  | i :: rest, w => request s slot w i fun n => arguments s c slot rest (put w i n)

def full (s : Site) (c : Clock) (slot : Nat) (order : List Op) (a : Action) :=
  LocalCEvaluation.Tree.access a fun e =>
    chain (fun _ => .done e) (arguments s c slot order (fun _ => 0))

def values (s : Site) (m : Memory) (base : Nat) : Values Op
  | .pointer | .address => base
  | .field => scalar m (base + offset s) 8
  | .flag => state m s

variable {v : Visible} {m : Memory} {s : Site} {p : Policy} {f g : Files} {a : Action}
  {c : Clock} {base slot : Nat} {order : List Op} {e : Effect}

theorem erased (v : Visible) (s : Site) (c : Clock) (slot : Nat) (order : List Op) (w : Values Op) :
    Inserts v (.done ()) (arguments s c slot order w) := by
  induction order generalizing w with
  | nil => exact wordInserts
  | cons i xs ih =>
    rw [arguments]
    cases i
    · exact observeInserts fun _ => ih _
    · exact observeInserts fun _ => ih _
    · exact observeInserts fun _ => ih _
    · cases s <;> first | exact ih _ | exact observeInserts fun _ => ih _

structure Binding (m : Memory) (slot base : Nat) (s : Site) : Prop where
  storage : Field m slot
  value : scalar m slot 8 = base
  nonnull : base ≠ 0
  field : Address (base + offset s)
  separate : slot+8 ≤ base+offset s ∨ base+offset s+8 ≤ slot

theorem slotValue (env : Binding m slot base s) (w : Writes (base + offset s) a) (e : Effect) :
    Readable (install m a e) slot 8 ∧ scalar (install m a e) slot 8 = base := by
  have same : ∀ i, i < 8 → install m a e (slot+i) = m (slot+i) := by
    intro i hi
    have sep := env.separate
    have out : ¬ inside ⟨base+offset s,8⟩ (slot+i) := by
      change ¬ (base + offset s ≤ slot+i ∧ slot+i < base + offset s + 8)
      omega
    simp only [install, LocalCStored.destination w, if_neg out]
  constructor
  · intro i hi
    rw [same i hi]
    exact env.storage.live i hi
  · have bytes : window (install m a e) ⟨slot,8⟩ = window m ⟨slot,8⟩ := by
      apply List.ext_getElem
      · simp [window]
      · intro i _ h
        simp [window] at h ⊢
        exact same i h
    rw [scalar, bytes]
    exact env.value

theorem completed (v : Visible) (p : Policy) (f : Files) (clock : CanOpen c)
    (active : c.inside = true) (env : Binding m slot base s) (w : Writes (base + offset s) a)
    (arg : Argument m (base + offset s) s) (ok : evaluate m a = some e)
    (allowed : legal labels needs order = true) :
    Certified v p (install m a e) f (arguments s c slot order (fun _ => 0))
      (emitted p f c s (base + offset s) e (install m a e)) := by
  let u := install m a e
  let goal := values s u base
  let out := emitted p f c s (base + offset s) e u
  have field := LocalCStored.field w env.field ok
  obtain ⟨valid, held⟩ := slotValue env w e
  have last : Certified v p u f (arguments s c slot [] goal) out := by
    have bound := field.bound
    have uint : scalar u (base+offset s) 8 < 2^64 := scalarFits _ 8
    have flag : state u s < 2^32 := by
      cases s with
      | pointer _ addr =>
        have h : scalar u addr 1 < 256 := scalarFits _ 1
        simp only [state]
        omega
      | _ => simp [state]
    have small : number s < 2^32 := by cases s <;> simp [number]
    unfold out emitted
    rw [show LocalCTest.little (e.writes.map LocalCFrame.value) = scalar u (base+offset s) 8 from
      (LocalCStored.value w ok).symm]
    have limit : base+offset s < 2^64 := by omega
    exact wordSafe v p u f clock active small field.nonnull limit uint flag
  have step : ∀ (i : Op) (regs : Values Op) (k : Nat → Code),
      (∀ j ∈ needs i, regs j = goal j) →
      (∀ x, Inserts v (.done ()) (k x)) →
      Certified v p u f (k (goal i)) out →
      Certified v p u f (request s slot regs i k) out := by
    intro i regs k ready all rest
    cases i with
    | address | pointer =>
      apply observeSafe valid all
      rw [held]
      exact rest
    | field =>
      have got : regs .pointer = base := ready .pointer (by decide)
      rw [request, got]
      exact observeSafe field.live all rest
    | flag =>
      cases s with
      | pointer reverse addr =>
        exact observeSafe (LocalCStored.flagRead w field arg.2.2) all rest
      | _ => exact rest
  have go : ∀ (xs prev : List Op) (regs : Values Op), ordered needs prev xs = true →
      (∀ j, j ∈ prev ∨ j ∈ xs) → (∀ j ∈ prev, regs j = goal j) →
      Certified v p u f (arguments s c slot xs regs) out := by
    intro xs
    induction xs with
    | nil =>
      intro prev regs _ total known
      have same : regs = goal := funext fun j => known j ((total j).resolve_right List.not_mem_nil)
      rw [same]
      exact last
    | cons i xs ih =>
      intro prev regs validOrder total known
      obtain ⟨ready,tail⟩ := Bool.and_eq_true_iff.mp validOrder
      rw [arguments]
      apply step _ _ _ (fun j h => known j (List.contains_iff_mem.mp (List.all_eq_true.mp ready j h)))
        (fun _ => erased ..)
      apply ih (i::prev) _ tail
      · intro j
        simpa only [List.mem_cons, or_assoc, or_left_comm, or_comm] using total j
      · intro j seen
        by_cases eq : j = i
        · simp [put, eq]
        · rw [put, if_neg eq]
          exact known j ((List.mem_cons.mp seen).resolve_left eq)
  obtain ⟨permutation,validOrder⟩ := Bool.and_eq_true_iff.mp allowed
  exact go order [] _ validOrder
    (fun j => .inr ((List.isPerm_iff.mp permutation).mem_iff.mpr (by cases j <;> decide))) (by simp)

theorem header (v : Visible) (p : Policy) (f : Files) (clock : CanOpen c)
    (active : c.inside = true) (env : Binding m slot base s) (w : Writes (base + offset s) a)
    (visible : Public v (base+offset s) 8) (arg : Argument m (base+offset s) s)
    (allowed : legal labels needs order = true) :
    let measured := full s c slot order a
    sources s ∧ Inserts v (LocalCStored.original a) measured ∧ Ready p measured m f ∧
    ∀ e, evaluate m a = some e →
      let u := install m a e
      Eval p (LocalCStored.original a) m f e u f [.access a e] ∧
      Eval p measured m f e u (emitted p f c s (base+offset s) e u) [.access a e] := by
  refine ⟨locations s, ?_, ?_, ?_⟩
  · apply Inserts.access (LocalCStored.permission w visible)
    intro e
    exact LocalCEvaluation.sequence (k := fun _ => .done e) (l := fun _ => .done e)
      (erased ..) (fun _ => .done)
  · rw [full, Ready]
    intro e ok
    have done := completed v p f clock active env w arg ok allowed
    exact LocalCMove.continueReady done.inserted done.ready (fun _ _ _ => True.intro)
  · intro e ok
    exact ⟨.access ok .done,
      .access ok (LocalCStored.carry (completed v p f clock active env w arg ok allowed).run e)⟩

theorem controls :
    legal labels needs [.pointer,.flag,.address,.field] = true ∧
    legal labels needs [.field,.address,.pointer,.flag] = false ∧
    legal labels needs [.pointer,.field,.flag] = false ∧
    legal labels needs [.pointer,.pointer,.field,.flag] = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``locations
  checkNativeProofAxioms ``erased
  checkNativeProofAxioms ``slotValue
  checkNativeProofAxioms ``completed
  checkNativeProofAxioms ``header
  checkNativeProofAxioms ``controls

end NativeProof.LocalCDirectHeader
