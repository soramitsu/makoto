import HostPayloadRelease
import TaskSelectionVerdict

/-! Enumerate every handle once per occurrence. Quotienting the list
    by permutation preserves the multiplicity of repeated handles. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s : SharedHeap.State}
    {read : Tasks.Cell V → List Nat} {a : Tasks.Pool Q V} {refs : List Nat}
    {q : Q} {m : Tasks.Machine Q V F} {root n : Nat}

def entries {α : Type} (f : Option α → List Nat) (h : Tasks.Table α) :=
  (List.range h.next).flatMap fun i => f (h.read i)

def inspect (view : View Q V) (read : Tasks.Cell V → List Nat) (a : Tasks.Pool Q V) :=
  entries view.ids a.tasks ++ entries (held read) a.cells

theorem viewed (v : View Q V) (h : Tasks.Table (Tasks.Thread Q V)) (id : Nat) :
    (entries v.ids h).count id = v.count h id := by
  obtain ⟨n,f⟩ := h
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((List.range (n+1)).flatMap fun i => v.ids (f i)).count id =
      v.count ⟨n,f⟩ id + (v.ids (f n)).count id
    rw [List.range_succ,List.flatMap_append,List.count_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact congrArg (· + (v.ids (f n)).count id) ih

theorem cells (read : Tasks.Cell V → List Nat) (h : Books V) (id : Nat) :
    (entries (held read) h).count id = count read h id := by
  rw [count,← viewed]
  simp only [entries,asJobs,slots]

theorem occurrences (id : Nat) : (inspect view read a).count id = total view read a id := by
  rw [inspect,List.count_append,viewed,cells]
  rfl

def balanced (view : View Q V) (read : Tasks.Cell V → List Nat)
    (a : Tasks.Pool Q V) (refs : List Nat) : Bool :=
  decide (refs.Perm (inspect view read a))

theorem counted : balanced view read a refs = true ↔ ∀ id, refs.count id = total view read a id := by
  simp only [balanced,decide_eq_true_eq,List.perm_iff_count,occurrences]

theorem aligned (ok : Good s) :
    balanced view read a s.refs = true ↔ Holds view read s a :=
  counted.trans ⟨fun h => ⟨ok,h⟩,Holds.counts⟩

#print axioms viewed
#print axioms cells
#print axioms occurrences
#print axioms counted
#print axioms aligned
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
