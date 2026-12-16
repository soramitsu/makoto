import PayloadCall

/-!
Replace only the logical pointer word of each owned descriptor. This
leaves both full 64-bit size words in place. The caller, selection and
destruction rules commute with this translation even when addresses
are reused across calls. The byte execution needs the additional
liveness and separation conditions of PlainMove.
-/
namespace NativeProof.PlainEdit
open PayloadC (Raw)
open PayloadEdits (Pair)
open PayloadFlow (Log)
open PayloadPredict (Chains)
open TableHeap (Data)
open TableReplay (Input)
open GrowHeap (Heap)
open TableABI (Stored)
open PayloadRead (inventory)
open PayloadInput (args)

def translate (base : Nat → Nat) (d : Raw) : Raw :=
  match PayloadC.owner d with
  | none => d
  | some p => TableABI.word 8 (base p) ++ d.drop 8

abbrev ValidImage (bank physical : Heap) (base : Nat → Nat) (ds : List Raw) : Prop :=
  ∀ raw ∈ ds, ∀ v, Stored bank v raw → Stored physical v (translate base raw)

def entry (base : Nat → Nat) (e : Pair) : Pair :=
  (translate base e.1, translate base e.2)

def arguments (base : Nat → Nat) (d : Data) : Data :=
  ⟨translate base d.key, translate base d.value⟩

def log (base : Nat → Nat) (l : Log) : Log :=
  ⟨l.inside.map (translate base), l.caller.map (translate base),
   l.previous.map (translate base), l.error⟩

def chains (base : Nat → Nat) (cs : Chains) : Chains :=
  fun i => (cs i).map (entry base)

theorem unchanged (base : Nat → Nat) {d : Raw} (empty : PayloadC.owner d = none) :
    translate base d = d := by rw [translate, empty]

theorem preserves (base : Nat → Nat) (d : Raw) :
    (translate base d).drop 8 = d.drop 8 := by
  unfold translate
  cases PayloadC.owner d with
  | none => rfl
  | some p =>
    have size : (TableABI.word 8 (base p)).length = 8 := rfl
    exact List.drop_left' size

theorem inputs (base : Nat → Nat) (x : Input) (d : Data) :
    args x (arguments base d) = (args x d).map (translate base) := by
  unfold args
  cases x.value <;> rfl

theorem fields (base : Nat → Nat) (xs : List Pair) :
    PayloadFlow.fields (xs.map (entry base)) =
      (PayloadFlow.fields xs).map (translate base) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [PayloadFlow.fields, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    rfl

theorem transfer (base : Nat → Nat) (x : Input) (d : Data) (xs : List Pair)
    (pos : Option Nat) (ok : Bool) :
    PayloadFlow.edit x (arguments base d) (xs.map (entry base)) pos ok =
      Prod.map (List.map (entry base)) (log base) (PayloadFlow.edit x d xs pos ok) := by
  cases pos with
  | none =>
    cases hv : x.value <;> cases ok <;>
      simp [PayloadFlow.edit, hv, Prod.map, arguments, entry, log]
  | some i =>
    have old : (xs.map (entry base))[i]?.getD ([], []) =
        entry base (xs[i]?.getD ([], [])) := by
      rw [List.getElem?_map]
      cases xs[i]? <;> rfl
    cases hv : x.value <;>
      simp only [PayloadFlow.edit, hv, old, Prod.map, List.map_take, List.map_drop,
        List.map_append] <;> rfl

theorem dispatch (base : Nat → Nat) (x : Input) (d : Data) (xs : List Pair)
    (h : Nat) (pos : Option Nat) (ok : Bool) :
    PayloadFlow.caller x (arguments base d) (xs.map (entry base)) h pos ok =
      (PayloadFlow.caller x d xs h pos ok).map (log base) := by
  rw [PayloadFlow.projected, PayloadFlow.projected, transfer]
  rfl

theorem predict (base : Nat → Nat) (t : HistoryTable.TableState) (cs : Chains)
    (x : Input) (d : Data) :
    PayloadPredict.next t (chains base cs) x (arguments base d) =
      Prod.map (chains base) (log base) (PayloadPredict.next t cs x d) := by
  simp only [PayloadPredict.next, chains, transfer, Prod.map]
  refine Prod.ext ?_ rfl
  funext j
  dsimp only [chains]
  split <;> rfl

run_cmd do
  checkNativeProofAxioms ``unchanged
  checkNativeProofAxioms ``preserves
  checkNativeProofAxioms ``inputs
  checkNativeProofAxioms ``fields
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``dispatch
  checkNativeProofAxioms ``predict

end NativeProof.PlainEdit
