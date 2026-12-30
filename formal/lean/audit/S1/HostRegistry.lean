import CooperativeCore

/-! A scheduler slot retains its task number after completion.
    Only unfinished tasks require a saved stack. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {V : Type} {s : Pool V} {ts us : Queue Unit V} {P Q : Nat → Prop} {n k : Nat}

def Listed (P : Nat → Prop) (n : Nat) (ts : Queue Unit V) : Prop :=
  (ids ts).Nodup ∧ ∀ t ∈ ts, 0 < t.status.id ∧ t.status.id < n ∧
    (t.status.result = none → P t.status.id)

def full (s : Pool V) : Queue Unit V := ⟨s.current,()⟩ :: s.rest

def Valid (P : Nat → Prop) (s : Pool V) :=
  s.current.result = none ∧ Listed P s.next (full s)

theorem cons {t : Thread Unit V} :
    Listed P n (t :: ts) ↔
    t.status.id ∉ ids ts ∧ 0 < t.status.id ∧ t.status.id < n ∧
    (t.status.result = none → P t.status.id) ∧ Listed P n ts := by
  simp only [Listed,ids,List.map_cons,List.nodup_cons,List.forall_mem_cons]
  grind

theorem head : Valid P s ↔
    s.current.result = none ∧ s.current.id ∉ ids s.rest ∧
    0 < s.current.id ∧ s.current.id < s.next ∧ P s.current.id ∧ Listed P s.next s.rest := by
  simp only [Valid,full,cons]
  grind

theorem permuted (ok : Listed P n ts) (same : us.Perm ts) : Listed P n us :=
  ⟨(same.map _).nodup_iff.mpr ok.1,fun t h => ok.2 t (same.mem_iff.mp h)⟩

theorem change (ok : Listed P n ts) (f : Meta V → Meta V)
    (same : ∀ x, (f x).id = x.id ∧ (f x).result = x.result) :
    Listed P n (ts.map fun t => {t with status := f t.status}) ∧
    ids (ts.map fun t => {t with status := f t.status}) = ids ts := by
  have eq : ids (ts.map fun t => {t with status := f t.status}) = ids ts := by
    simp [ids,Function.comp_def,fun x => (same x).1]
  refine ⟨⟨eq.symm ▸ ok.1,?_⟩,eq⟩
  intro t h
  obtain ⟨u,seen,rfl⟩ := List.mem_map.mp h
  simp only [(same _).1,(same _).2]
  exact ok.2 u seen

theorem edited (ok : Listed P s.next s.rest) (i : Nat) (f : Meta V → Meta V)
    (same : ∀ x, (f x).id = x.id ∧ (f x).result = x.result) :
    Listed P s.next (replace s i f).rest ∧ ids (replace s i f).rest = ids s.rest := by
  let g := fun x : Meta V => if x.id = i then f x else x
  have rule : ∀ x, (g x).id = x.id ∧ (g x).result = x.result := by
    intro x
    unfold g
    split
    · exact same x
    · exact ⟨rfl,rfl⟩
  have eq : (replace s i f).rest = s.rest.map fun t => {t with status := g t.status} := by
    apply List.map_congr_left
    intro t _
    simp only [g]
    split <;> rfl
  rw [eq]
  exact change ok g rule

theorem saved (s : Pool V) (m : Meta V) :
    (save s m).rest.Perm (⟨m,()⟩ :: s.rest) := List.mergeSort_perm _ _

theorem shrink (ok : Listed P n ts) (part : us.Sublist ts) : Listed P n us :=
  ⟨ok.1.sublist (part.map _),fun t h => ok.2 t (part.subset h)⟩

theorem lift (ok : Listed P n ts) (up : n ≤ k)
    (send : ∀ i ∈ ids ts, i < n → P i → Q i) : Listed Q k ts := by
  refine ⟨ok.1,?_⟩
  intro t mem
  obtain ⟨low,lt,has⟩ := ok.2 t mem
  exact ⟨low,Nat.lt_of_lt_of_le lt up,fun h =>
    send _ (List.mem_map.mpr ⟨t,mem,rfl⟩) lt (has h)⟩

theorem below (ok : Listed P n ts) (i : Nat) (mem : i ∈ ids ts) : i < n := by
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp mem
  exact (ok.2 t m).2.1

#print axioms head
#print axioms edited
#print axioms lift
end Makoto.S1.Cooperative.Network.Registry
