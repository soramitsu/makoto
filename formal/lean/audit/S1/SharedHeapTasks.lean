import SharedHeapCounts
import Tasks

/-! The reference balance is local to the participant of a Tasks.Fire
    transition. Live stacks and completed but not yet joined results
    both contribute to the global reference count. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure View (Q V : Type) where
  stack : Q → List Nat
  result : V → List Nat

variable {Q V : Type} {view : View Q V} {s t : State}
    {a b : Tasks.Table (Tasks.Thread Q V)}

def View.ids (view : View Q V) : Option (Tasks.Thread Q V) → List Nat
  | none => []
  | some (.live _ q) => view.stack q
  | some (.done _ v) => view.result v

private def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem lower {f g : Nat → Nat} {n : Nat} (same : ∀ j < n, f j = g j) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun j h => same j (by omega)),same n (by omega)]

private theorem changed {f g : Nat → Nat} {i n : Nat} (idx : i < n)
    (same : ∀ j, j ≠ i → f j = g j) :
    total f n + g i = total g n + f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,total]
    by_cases eq : n = i
    · rw [lower (f := f) (g := g) (n := n) fun j h => same j (by omega)]
      rw [eq]
      omega
    · have := ih (by omega)
      rw [same n eq]
      omega

def View.count (view : View Q V) (a : Tasks.Table (Tasks.Thread Q V)) (id : Nat) :=
  total (fun j => (view.ids (a.read j)).count id) a.next

theorem put (view : View Q V) {i : Nat} (idx : i < a.next) (dest : Option (Tasks.Thread Q V))
    (id : Nat) :
    view.count (a.put i dest) id + (view.ids (a.read i)).count id =
    view.count a id + (view.ids dest).count id := by
  have ok := changed (f := fun j => (view.ids ((a.put i dest).read j)).count id)
    (g := fun j => (view.ids (a.read j)).count id) idx (by
      intro j ne
      simp [Tasks.Table.put,ne])
  simpa [View.count,Tasks.Table.put] using ok

theorem push (view : View Q V) (a : Tasks.Table (Tasks.Thread Q V))
    (thread : Tasks.Thread Q V) (id : Nat) :
    view.count (a.push thread) id = view.count a id + (view.ids (some thread)).count id := by
  unfold View.count
  change total _ (a.next+1) = _
  rw [total]
  congr 1
  · apply lower
    intro j h
    simp [Tasks.Table.push,Tasks.Table.put,Nat.ne_of_lt h]
  · simp [Tasks.Table.push,Tasks.Table.put]

structure Aligned (view : View Q V) (s : State) (a : Tasks.Table (Tasks.Thread Q V)) : Prop where
  good : Good s
  count : ∀ id, s.refs.count id = view.count a id

/-- All premises concern the old/new contents of affected scheduler
    slots only. In particular the fork case cannot count a reference
    as a move if the parent also retains it. -/
inductive Update (view : View Q V) (s : State) (a : Tasks.Table (Tasks.Thread Q V)) (t : State) :
    Tasks.Table (Tasks.Thread Q V) → Prop where
  | edit {i dest} (idx : i < a.next)
      (localStep : Balance s t (view.ids (a.read i)) (view.ids dest)) :
      Update view s a t (a.put i dest)
  | fork {i dest child} (idx : i < a.next)
      (localStep : Balance s t (view.ids (a.read i))
        (view.ids dest ++ view.ids (some child))) :
      Update view s a t ((a.put i dest).push child)
  | reap {i dest worker} (idx : i < a.next) (atWorker : worker < a.next) (other : worker ≠ i)
      (localStep : Balance s t (view.ids (a.read i) ++ view.ids (a.read worker)) (view.ids dest)) :
      Update view s a t ((a.put i dest).put worker none)

theorem preserve (ok : Aligned view s a) (step : Update view s a t b) :
    Aligned view t b ∧ t.books.Perm s.books := by
  cases step with
  | edit idx bal =>
    refine ⟨⟨bal.kept.1,fun id => ?_⟩,bal.kept.2⟩
    have localStep := bal.counts id
    rw [ok.count] at localStep
    exact Nat.add_right_cancel (localStep.trans (put view idx _ id).symm)
  | fork idx bal =>
    refine ⟨⟨bal.kept.1,fun id => ?_⟩,bal.kept.2⟩
    have localStep := bal.counts id
    rw [ok.count,List.count_append] at localStep
    rw [push]
    rename_i i dest child
    have := put view idx dest id
    omega
  | reap idx atWorker other bal =>
    rename_i i dest worker
    refine ⟨⟨bal.kept.1,fun id => ?_⟩,bal.kept.2⟩
    have localStep := bal.counts id
    rw [ok.count,List.count_append] at localStep
    have parent := put view idx dest id
    have child := put view (a := a.put i dest) atWorker none id
    have old : (a.put i dest).read worker = a.read worker := if_neg other
    rw [old,show view.ids none = [] from rfl,List.count_nil] at child
    omega

theorem retiredLast {src slot : Nat} {xs : List Nat} {c : Cell} {rs : List Entry}
    (ok : Aligned view s a) (found : pick src s.cells = some (.active slot xs c,rs))
    (ran : drop s src = some t) :
    t.data.store.retired = (if view.count a c.id = 1 then c.ids else []) ++ s.data.store.retired := by
  obtain ⟨_,op,_,_,paid⟩ := releaseBalance ok.good found
  rw [ran] at op
  cases op
  rw [← ok.count]
  exact paid

end Makoto.S1.Raw.Full.SharedHeap.Schedule
