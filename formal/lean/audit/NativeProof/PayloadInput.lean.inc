import PayloadC

/-!
The caller supplies separate descriptors even for equal strings. A
remove borrows its query until the call returns. The direct C harness
owns that query and releases it after the call. The input heap holds
all upcoming arguments at once in this model.
-/
namespace NativeProof.PayloadInput
open TableReplay (Input)
open TableHistory (Supply)
open GrowHeap (Heap)
open PayloadC (Raw)
open TableHeap (Data)

def args (x : Input) (d : Data) : List Raw :=
  match x.value with
  | none => [d.key]
  | some _ => [d.key, d.value]

def pending (supply : Supply) (n : Nat) : List Input → List Raw
  | [] => []
  | x :: xs => args x (supply n x) ++ pending supply (n+1) xs

def Ready (bank : Heap) (supply : Supply) (n : Nat) : List Input → Prop
  | [] => True
  | x :: xs =>
    TableABI.Stored bank x.key (supply n x).key ∧
    TableABI.Supplied bank x (supply n x) ∧ Ready bank supply (n+1) xs

theorem stored {bank : Heap} {supply : Supply} {n : Nat} {xs : List Input}
    (ready : Ready bank supply n xs) :
    ∀ d ∈ pending supply n xs, ∃ v, TableABI.Stored bank v d := by
  induction xs generalizing n with
  | nil => simp [pending]
  | cons x xs ih =>
    obtain ⟨key, data, rest⟩ := ready
    intro d mem
    rw [pending, List.mem_append] at mem
    rcases mem with arg | later
    · unfold args at arg
      unfold TableABI.Supplied at data
      cases eq : x.value with
      | none =>
        rw [eq, List.mem_singleton] at arg
        exact arg.symm ▸ ⟨_, key⟩
      | some v =>
        rw [eq] at data
        rw [eq, List.mem_cons, List.mem_singleton] at arg
        rcases arg with rfl | rfl
        · exact ⟨_, key⟩
        · exact ⟨_, data.2⟩
    · exact ih rest _ later

run_cmd checkNativeProofAxioms ``stored

end NativeProof.PayloadInput
