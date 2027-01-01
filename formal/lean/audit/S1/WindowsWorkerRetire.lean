import WindowsWorkerFamily
import WindowsWorkerOrders

/-! A family of fresh workers may interleave their join and detach
    actions with the rest of the registry. At the task lock it suffices
    to check their individual orders and the remaining history. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false

variable {V : Type} {s t : State V} {ks : List Nat} {xs : List (Change V)}

def Orders (s : State V) (ks : List Nat) (xs : List (Change V)) : Prop :=
  ∀ k, k ∈ ks → ∃ j v, find k s.rows = some {owner := some j} ∧
    ((k ≠ j ∧ JoinOrder j v (xs.flatMap (actions k))) ∨ DetachOrder j v (xs.flatMap (actions k)))

theorem retirement (hs : Valid s) (ht : Valid t) (unique : ks.Nodup)
    (bound : ∀ k, k ∈ ks → 1 < k ∧ k ≤ s.last) (orders : Orders s ks xs)
    (gone : ∀ k, k ∈ ks → find k t.rows = none) :
    Trace s xs t ↔
      Interleaving (Split.clear ks (view s)) (Split.outside ks xs) (Split.clear ks (view t)) := by
  rw [families hs ht unique bound]
  refine ⟨And.left,fun back => ⟨back,?_⟩⟩
  intro k mem
  obtain ⟨child,issued⟩ := bound k mem
  obtain ⟨j,v,initial,order⟩ := orders k mem
  refine ⟨child,Nat.lt_succ_of_le issued,?_⟩
  simp only [view,initial,gone k mem]
  rcases order with ⟨other,joined⟩ | detached
  · exact joinOrder other joined
  · exact detachOrder k detached

private theorem issuedRows {rows : Rows V} {n : Nat} (order : Ordered n rows) :
    (rows.map Prod.fst).Nodup ∧ ∀ k, k ∈ rows.map Prod.fst → 1 < k ∧ k < n := by
  induction rows generalizing n with
  | nil => simp
  | cons pair rows ih =>
    obtain ⟨i,row⟩ := pair
    obtain ⟨child,lt,tail⟩ := order
    obtain ⟨unique,older⟩ := ih tail
    refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl i (older i h).2,unique⟩,?_⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl | prev
    · exact ⟨child,lt⟩
    · exact ⟨(older k prev).1,Nat.lt_trans (older k prev).2 lt⟩

private theorem clearRows {rows : Rows V} {n : Nat} (order : Ordered n rows) (last : Nat) :
    Split.clear (rows.map Prod.fst) (view ⟨last,rows⟩) =
      Split.clear (rows.map Prod.fst) (view ⟨last,[]⟩) := by
  induction rows generalizing n with
  | nil => rfl
  | cons pair rows ih =>
    obtain ⟨i,row⟩ := pair
    have drop : (view ⟨last,(i,row)::rows⟩).put i none = view ⟨last,rows⟩ := by
      unfold view Tasks.Table.put
      congr
      funext k
      by_cases eq : k = i
      · subst k
        simp [fresh order.2.2 (Nat.le_refl i)]
      · simp [find,eq]
    have empty : (view (V := V) ⟨last,[]⟩).put i none = view ⟨last,[]⟩ :=
      Split.unchanged _ _
    simp only [List.map_cons,Split.clear,drop,empty]
    exact ih order.2.2

/-- If every remaining row retires and there are no other changes,
    the final list is empty. The counter still includes any holes. -/
theorem retireAll (hs : Valid s) (orders : Orders s (s.rows.map Prod.fst) xs)
    (off : Split.outside (s.rows.map Prod.fst) xs = []) :
    Trace s xs ⟨s.last,[]⟩ := by
  obtain ⟨unique,bound⟩ := issuedRows hs.2.2
  have ht : Valid (V := V) ⟨s.last,[]⟩ := ⟨hs.1,hs.2.1,trivial⟩
  apply (retirement hs ht unique
    (fun k h => ⟨(bound k h).1,Nat.le_of_lt_succ (bound k h).2⟩) orders (fun _ _ => rfl)).mpr
  rw [off,show Split.clear (s.rows.map Prod.fst) (view s) =
    Split.clear (s.rows.map Prod.fst) (view ⟨s.last,[]⟩) from clearRows hs.2.2 s.last]
  exact .nil _

#print axioms retirement
#print axioms retireAll
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
