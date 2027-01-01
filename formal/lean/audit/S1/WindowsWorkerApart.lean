import WindowsWorkerTable

/-! Remove the operations of one already issued worker, retaining all
    other activity, including launches and both kinds of failure. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
variable {V : Type}

def apart (k : Nat) : Change V → List (Change V)
  | .update i a e => if i = k then [] else [.update i a e]
  | c => [c]

namespace Split
variable {s : Registry V} {i k : Nat}

theorem unchanged (s : Registry V) (k : Nat) : s.put k (s.read k) = s := by
  unfold Tasks.Table.put
  congr
  funext j
  split
  · subst j; rfl
  · rfl

theorem overwrite (s : Registry V) (k : Nat) (u v : Slot V) :
    (s.put k u).put k v = s.put k v := by
  unfold Tasks.Table.put
  congr
  funext j
  by_cases eq : j = k <;> simp [eq]

theorem exchange (s : Registry V) (off : i ≠ k) (u v : Slot V) :
    (s.put i u).put k v = (s.put k v).put i u := by
  unfold Tasks.Table.put
  congr
  funext j
  by_cases atI : j = i
  · subst j; simp [off]
  · simp [atI]

theorem commute (old : k < s.next) (u : Slot V) (r : Row V) :
    (s.push r).put k u = (s.put k u).push r := by
  exact congrArg (fun t : Registry V => {t with next := s.next+1})
    (exchange s (Nat.ne_of_gt old) (some r) u)

#print axioms unchanged
#print axioms overwrite
#print axioms exchange
#print axioms commute
end Split
end Makoto.S1.Cooperative.Lifecycle.Windows
