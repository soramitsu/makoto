import HostFuelMass

namespace Makoto.S1.Cooperative.Network.Registry.Fuel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

theorem slotWork {out : Pool V}
    (seen : x.stack x.pool.current.id = some cfg)
    (drop : meter e.state + 1 ≤ meter cfg + 6*n)
    (paid : (∃ i, op = .spawn i) → 1 ≤ n) (k : Nat) :
    score (stacks cur p x op out e k) + atSlot x.pool.current.id 1 k ≤
      score (x.stack k) + atSlot x.pool.current.id (6*n) k + atSlot x.pool.next (2*n) k := by
  unfold stacks atSlot
  by_cases here : k = x.pool.current.id
  · subst k
    rw [seen,if_pos rfl,if_pos rfl,if_pos rfl]
    split
    · change 0 + 1 ≤ meter cfg + 6*n + _
      omega
    · change meter e.state + 1 ≤ meter cfg + 6*n + _
      omega
  rw [if_neg here,if_neg (Ne.symm here),if_neg (Ne.symm here)]
  cases op <;> try exact Nat.le_add_right _ _
  rename_i fid
  simp only
  split
  · rename_i atNew
    rw [if_pos atNew.2.symm]
    have := paid ⟨fid,rfl⟩
    have := seedScore cur p fid
    omega
  · exact Nat.le_add_right _ _

theorem stackWork {out : Pool V}
    (seen : x.stack x.pool.current.id = some cfg)
    (drop : meter e.state + 1 ≤ meter cfg + 6*n)
    (paid : (∃ i, op = .spawn i) → 1 ≤ n)
    (reserve : ∀ m, mass x.stack m ≤ i) (k : Nat) :
    mass (stacks cur p x op out e) k + 1 ≤ i + 8*n := by
  let j := k + x.pool.current.id + 1
  have cover : x.pool.current.id < j := by unfold j; omega
  have start := reserve j
  have bound := sumSlots x.stack (stacks cur p x op out e)
    x.pool.current.id x.pool.next 1 (6*n) (2*n) j (slotWork seen drop paid)
  rw [if_pos cover,if_pos cover] at bound
  have mono := massMono (stacks cur p x op out e) k j (by unfold j; omega)
  split at bound <;> omega

#print axioms slotWork
#print axioms stackWork
end Makoto.S1.Cooperative.Network.Registry.Fuel
