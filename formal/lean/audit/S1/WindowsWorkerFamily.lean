import WindowsWorkerSplit

/-! Rearrange any finite family of workers already issued at the cut.
    New launches, rollbacks and the remaining workers form the outside
    history. Operations in that history may move past any of the chosen
    workers, in either direction. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Split
set_option autoImplicit false
variable {V : Type} {s t : Registry V} {xs ys : List (Change V)}

def outside : List Nat → List (Change V) → List (Change V)
  | [],xs => xs
  | k::ks,xs => outside ks (xs.flatMap (apart k))

theorem intact {i k : Nat} (off : i ≠ k) (xs : List (Change V)) :
    (xs.flatMap (apart k)).flatMap (actions i) = xs.flatMap (actions i) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases c with
    | fail | skip | spawn => exact ih
    | update j a e =>
      by_cases same : j = k
      · subst j
        simpa [apart,actions,off] using ih
      · simp only [List.flatMap_cons,apart,if_neg same,List.cons_append,List.nil_append,ih]

def Independent (s t : Registry V) (ks : List Nat) (xs : List (Change V)) : Prop :=
  ∀ k, k ∈ ks → 1 < k ∧ k < s.next ∧
    Run (s.read k) (xs.flatMap (actions k)) (t.read k) ∧
    (∀ a e, (a,e) ∈ xs.flatMap (actions k) → a ≠ .reserve k)

def clear : List Nat → Registry V → Registry V
  | [],s => s
  | k::ks,s => clear ks (s.put k none)

theorem restrict {ks : List Nat} (path : Interleaving s xs t)
    (bound : ∀ k, k ∈ ks → k < s.next) :
    Interleaving (clear ks s) (outside ks xs) (clear ks t) := by
  induction ks generalizing xs s t with
  | nil => exact path
  | cons k ks ih =>
    exact ih (forget (bound k List.mem_cons_self) path).1
      (fun i h => bound i (List.mem_cons_of_mem _ h))

theorem family {ks : List Nat} (distinct : ks.Nodup)
    (path : Interleaving (clear ks s) (outside ks ys) (clear ks t))
    (workers : Independent s t ks ys) : Interleaving s ys t := by
  induction ks generalizing ys s t with
  | nil => exact path
  | cons k ks ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    obtain ⟨child,old,own,safe⟩ := workers k List.mem_cons_self
    have legal : Independent (s.put k none) (t.put k none) ks (ys.flatMap (apart k)) := by
      intro i mem
      have diff : i ≠ k := by intro h; subst i; exact absent mem
      rw [intact diff]
      simpa [Tasks.Table.put,diff] using workers i (List.mem_cons_of_mem _ mem)
    have rest := ih unique path legal
    have all := merge (s := s.put k none) (t := t.put k none) (xs := ys) child old rest own safe
    rwa [overwrite,overwrite,unchanged,unchanged] at all

#print axioms intact
#print axioms restrict
#print axioms family
end Makoto.S1.Cooperative.Lifecycle.Windows.Split

namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
variable {V : Type}

theorem families {s t : State V} {ks : List Nat} {xs : List (Change V)}
    (hs : Valid s) (ht : Valid t) (unique : ks.Nodup)
    (bound : ∀ k, k ∈ ks → 1 < k ∧ k ≤ s.last) :
    Trace s xs t ↔
      Interleaving (Split.clear ks (view s)) (Split.outside ks xs) (Split.clear ks (view t)) ∧
      Split.Independent (view s) (view t) ks xs := by
  rw [concrete hs ht]
  have old (k : Nat) (h : k ∈ ks) : k < (view s).next := Nat.lt_succ_of_le (bound k h).2
  refine ⟨fun run => ⟨Split.restrict run old,?_⟩,fun h => Split.family unique h.1 h.2⟩
  intro k h
  exact ⟨(bound k h).1,old k h,(projectWorker (old k h) run).2,(Split.forget (old k h) run).2⟩

#print axioms families
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
