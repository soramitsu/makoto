import HostScheduleResultHandover

/-! A buffered join result has one owner and a unique value. Joining or
    detaching another thread cannot consume it. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def Buffered (s : Pool V) (i : Nat) (v : V) :=
  ∃ j ∈ s.rest, j.status.id = i ∧ ReadyValue j v

def Delivered (s : Pool V) (i : Nat) (v : V) :=
  s.current.id = i ∧ s.current.wake = none ∧ s.log.head? = some (i,.data v)

def Preserved (s : Pool V) (i : Nat) (v : V) :=
  Buffered s i v ∨ Delivered s i v

variable {i : Nat} {v : V}

theorem notCurrent (ok : Valid P s) (h : Buffered s i v) : i ≠ s.current.id := by
  obtain ⟨j,mem,rfl,_⟩ := h
  exact fun eq => (head.mp ok).2.1 (List.mem_map.mpr ⟨j,mem,eq⟩)

theorem uniqueValue (ok : Valid P s) (h : Buffered s i v) {w : V} (k : Buffered s i w) :
    v = w := by
  obtain ⟨j,one,rfl,_,_,a⟩ := h
  obtain ⟨t,two,eq,_,_,b⟩ := k
  cases uniqueId (head.mp ok).2.2.2.2.2.1 two one eq
  exact Option.some.inj (a.symm.trans b)

theorem preserveEdit (h : Buffered s i v) (k : Nat) (f : Meta V → Meta V)
    (same : ∀ m, m.id = k → m.id = i → m.result = none → m.wait = .ready →
      m.wake = some v → (f m).id = i ∧ (f m).result = none ∧
      (f m).wait = .ready ∧ (f m).wake = some v) : Buffered (replace s k f) i v := by
  obtain ⟨j,mem,slot,ready⟩ := h
  by_cases hit : j.status.id = k
  · exact ⟨{j with status := f j.status},List.mem_map.mpr ⟨j,mem,if_pos hit⟩,
      same _ hit slot ready.1 ready.2.1 ready.2.2⟩
  exact ⟨j,List.mem_map.mpr ⟨j,mem,if_neg hit⟩,slot,ready⟩

theorem preserveJoin (ok : Valid P s) (h : Buffered s i v) (k : Nat) (join : Bool) :
    Buffered (joinOrDetach s k join) i v := by
  unfold joinOrDetach
  split
  · exact h
  rename_i t found
  split
  · rename_i value has
    obtain ⟨j,mem,slot,pending⟩ := h
    have own := List.find?_some found
    have ne : j.status.id ≠ k := by
      intro eq
      have id : t.status.id = k := beq_iff_eq.mp own
      cases uniqueId (head.mp ok).2.2.2.2.2.1 (List.mem_of_find?_eq_some found) mem
        (id.trans eq.symm)
      rw [pending.1] at has
      contradiction
    exact ⟨j,List.mem_filter.mpr ⟨mem,by simpa using ne⟩,slot,pending⟩
  split
  · exact h
  exact preserveEdit h k (fun m => {m with detached := true})
    (fun _ _ eq empty wake value => ⟨eq,empty,wake,value⟩)

#print axioms notCurrent
#print axioms uniqueValue
#print axioms preserveEdit
#print axioms preserveJoin
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
