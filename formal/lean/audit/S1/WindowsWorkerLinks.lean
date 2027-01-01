import WindowsWorkerTable

/-! The list seen while holding tasks_lock, with the permanent root omitted.
    Entries are newest first. The concrete counter holds the last id used,
    even when creating a thread failed after insertion at the head. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

abbrev Rows (V : Type) := List (Nat × Row V)

def find (i : Nat) : Rows V → Slot V
  | [] => none
  | (j,r)::xs => if i = j then some r else find i xs

/-- Stop at the first matching link, replacing it with its successor on
    removal. While the worker remains linked its identity cannot change. -/
def write (i : Nat) (v : Slot V) : Rows V → Rows V
  | [] => []
  | (j,r)::xs =>
    if i = j then
      match v with
      | some u => (j,u)::xs
      | none => xs
    else (j,r)::write i v xs

def Ordered (limit : Nat) : Rows V → Prop
  | [] => True
  | (i,_)::xs => 1 < i ∧ i < limit ∧ Ordered i xs

variable {limit i j : Nat} {v : Slot V} {xs : Rows V}

theorem fresh (h : Ordered limit xs) (hi : limit ≤ i) : find i xs = none := by
  induction xs generalizing limit with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨k,r⟩ := pair
    obtain ⟨_,bound,rest⟩ := h
    simp only [find,if_neg (show i ≠ k by omega)]
    exact ih rest (by omega)

theorem writeOrdered (h : Ordered limit xs) (i : Nat) (v : Slot V) :
    Ordered limit (write i v xs) := by
  induction xs generalizing limit with
  | nil => trivial
  | cons pair xs ih =>
    obtain ⟨k,r⟩ := pair
    obtain ⟨worker,bound,rest⟩ := h
    simp only [write]
    split
    · cases v with
      | some => exact ⟨worker,bound,rest⟩
      | none =>
        cases xs with
        | nil => trivial
        | cons pair ys =>
          obtain ⟨l,u⟩ := pair
          exact ⟨rest.1,Nat.lt_trans rest.2.1 bound,rest.2.2⟩
    · exact ⟨worker,bound,ih rest⟩

theorem writeRead (h : Ordered limit xs) (hit : find i xs ≠ none) (v : Slot V) (j : Nat) :
    find j (write i v xs) = if j = i then v else find j xs := by
  induction xs generalizing limit with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨k,r⟩ := pair
    obtain ⟨_,_,rest⟩ := h
    by_cases same : i = k
    · subst k
      have gone := fresh rest (Nat.le_refl i)
      cases v <;> by_cases eq : j = i <;> simp [write,find,eq,gone]
    · have sub : find i xs ≠ none := by simpa [find,same] using hit
      by_cases eq : j = k
      · subst j
        simp [write,find,same,Ne.symm same]
      · simp only [write,if_neg same,find,if_neg eq,ih rest sub]

structure State (V : Type) where
  last : Nat
  rows : Rows V

def start : State V := ⟨1,[]⟩
def view (s : State V) : Registry V := ⟨s.last + 1, fun i => find i s.rows⟩
def Valid (s : State V) : Prop :=
  1 ≤ s.last ∧ s.last < 2^64 ∧ Ordered (s.last+1) s.rows

theorem initial : Valid (start : State V) :=
  ⟨Nat.le_refl 1,show 1 < 2^64 by decide,trivial⟩

theorem visible {s : State V} (ok : Valid s) (i : Nat) (v : Slot V)
    (hit : find i s.rows ≠ none) :
    view ⟨s.last,write i v s.rows⟩ = (view s).put i v := by
  unfold view Tasks.Table.put
  exact congrArg (Tasks.Table.mk (α := Row V) (s.last+1)) (funext (writeRead ok.2.2 hit v))

#print axioms fresh
#print axioms writeOrdered
#print axioms writeRead
#print axioms initial
#print axioms visible
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
