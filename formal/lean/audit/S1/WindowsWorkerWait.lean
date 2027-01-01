import WindowsWorkerRegistry

/-! The joiner drops the lock between reservation and collection. Project
    the whole intervening trace, including failed spawns. No other worker
    can remove the reserved row or replace its value even if the joiner
    is never scheduled again. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

def held (i : Nat) (v : Option V) : Slot V :=
  some {joined := some i, result := v}

def Taken (i : Nat) (v : V) (xs : List (Event V × Effect V)) (s : Slot V) : Prop :=
  (xs = [] ∧ s = held i (some v)) ∨
  (xs = [(.collect i,.copy i v)] ∧ s = none)

def Waiting (i : Nat) (xs : List (Event V × Effect V)) (s : Slot V) : Prop :=
  (xs = [] ∧ s = held i none) ∨
  ∃ v rest, xs = (.finish v, .keep) :: rest ∧ Taken i v rest s

variable {i : Nat} {v : V} {xs : List (Event V × Effect V)} {s : Slot V}

theorem afterFinish (run : Run (held i (some v)) xs s) : Taken i v xs s := by
  cases run with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons _ a t e ys _ go rest =>
    right
    cases a <;> simp [held,step] at go
    obtain ⟨rfl,rfl,rfl⟩ := go
    cases rest with
    | nil => exact ⟨rfl,rfl⟩
    | cons denied _ => contradiction

theorem whileWaiting (run : Run (held i none) xs s) : Waiting i xs s := by
  cases run with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons _ a t e ys _ go rest =>
    right
    cases a <;> simp [held,step] at go
    obtain ⟨rfl,rfl⟩ := go
    exact ⟨_,_,rfl,afterFinish rest⟩

/-- Reservation rules exclude self-join globally, including at cuts
    that are far removed from the acquisition of the handle. -/
def Separate (s : Registry V) : Prop :=
  ∀ k, (s.read k).bind Row.joined ≠ some k

private theorem different {k : Nat} {a : Event V} {t : Slot V} {e : Effect V}
    (old : s.bind Row.joined ≠ some k) (other : a ≠ .reserve k)
    (go : step s a = some (t,e)) : t.bind Row.joined ≠ some k := by
  cases s with
  | none => contradiction
  | some r =>
    cases a with
    | transfer i j =>
      simp only [step] at go
      split at go <;> simp at go
      rw [← go.1]; exact old
    | reserve i =>
      simp only [step] at go
      split at go <;> simp at go
      rw [← go.1]
      intro same
      exact other (congrArg Event.reserve (Option.some.inj same))
    | detach i =>
      simp only [step] at go
      split at go
      · cases h : r.result <;> simp [h] at go <;> rw [← go.1]
        · exact old
        · exact nofun
      · contradiction
    | finish v =>
      simp only [step] at go
      split at go
      · contradiction
      · split at go <;> simp at go <;> rw [← go.1]
        · exact nofun
        · exact old
    | collect i =>
      simp [step] at go
      obtain ⟨_,_,_,rfl,_⟩ := go
      exact nofun

theorem separate {r t : Registry V} {events : List (Change V)}
    (ok : Separate r) (run : Interleaving r events t) : Separate t := by
  induction run with
  | nil => exact ok
  | @cons r m _ a _ h _ ih =>
    apply ih
    intro k
    cases h with
    | fail | skip => exact ok k
    | spawn j _ =>
      simp only [Tasks.Table.push,Tasks.Table.put]
      split
      · exact nofun
      · exact ok k
    | @update i a u e _ other go =>
      simp only [Tasks.Table.put]
      split
      · subst k
        exact different (ok i) other go
      · exact ok k

namespace Links
variable {s t : State V} {worker joiner : Nat} {out : Option V} {changes : List (Change V)}

theorem workerId (ok : Valid s)
    (row : find worker s.rows = held joiner out) : 1 < worker := by
  have order := ok.2.2
  generalize s.rows = rows at row order
  generalize s.last + 1 = limit at order
  induction rows generalizing limit with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨k,r⟩ := pair
    by_cases eq : worker = k
    · rw [eq]; exact order.1
    · simp only [find,if_neg eq] at row
      exact ih row k order.2.2

theorem distinct (trace : Trace start changes s)
    (row : find worker s.rows = held joiner out) : worker ≠ joiner := by
  have avoid := separate (fun _ => by exact nofun) (projects initial trace).2 worker
  change (find worker s.rows).bind Row.joined ≠ some worker at avoid
  rw [row] at avoid
  intro same
  exact avoid (congrArg some same.symm)

theorem reservation (ok : Valid s)
    (row : find worker s.rows = held joiner out) (run : Trace s changes t) :
    match out with
    | none => Waiting joiner (changes.flatMap (actions worker)) (find worker t.rows)
    | some v => Taken joiner v (changes.flatMap (actions worker)) (find worker t.rows) := by
  have bound : worker < (view s).next := by
    apply Nat.lt_of_not_le
    intro hi
    have miss := fresh ok.2.2 hi
    rw [row] at miss
    contradiction
  have r := (projectWorker bound (projects ok run).2).2
  change Run (find worker s.rows) _ (find worker t.rows) at r
  rw [row] at r
  cases out with
  | none => exact whileWaiting r
  | some v => exact afterFinish r

/-- Publishing the return value leaves the joiner as sole collector.
    This does not presume a successful signal or wait. -/
theorem publish (ok : Valid s) (child : 1 < worker)
    (row : find worker s.rows = held joiner none) (v : V) :
    ∃ u, Step s (.update worker (.finish v) .keep) u ∧
      Valid u ∧ find worker u.rows = held joiner (some v) := by
  have go : step (find worker s.rows) (.finish v) = some (held joiner (some v),.keep) := by
    rw [row]; rfl
  have hit : find worker s.rows ≠ none := by rw [row]; exact nofun
  refine ⟨_,.update child (by intro h; cases h) go,
    ⟨ok.1,ok.2.1,writeOrdered ok.2.2 _ _⟩,?_⟩
  exact (writeRead ok.2.2 hit _ worker).trans (if_pos rfl)

theorem collect (ok : Valid s) (child : 1 < worker)
    (row : find worker s.rows = held joiner (some v)) :
    ∃ u, Step s (.update worker (.collect joiner) (.copy joiner v)) u ∧
      Valid u ∧ find worker u.rows = none ∧
      ∀ (tail : List (Change V)) z, Trace u tail z →
        find worker z.rows = none ∧ tail.flatMap (actions worker) = [] := by
  have go : step (find worker s.rows) (.collect joiner) = some (none,.copy joiner v) := by
    simp [row,held,step]
  have hit : find worker s.rows ≠ none := by rw [row]; exact nofun
  have old : worker < s.last + 1 := Nat.lt_of_not_le (fun h => hit (fresh ok.2.2 h))
  let u := {s with rows := write worker none s.rows}
  have next : Valid u := ⟨ok.1,ok.2.1,writeOrdered ok.2.2 _ _⟩
  have gone : find worker u.rows = none := (writeRead ok.2.2 hit _ worker).trans (if_pos rfl)
  refine ⟨u,.update child (by intro h; cases h) go,next,gone,?_⟩
  intro tail z trace
  exact absent (s := view u) old gone (projects next trace).2

end Links
#print axioms afterFinish
#print axioms whileWaiting
#print axioms separate
#print axioms Links.workerId
#print axioms Links.distinct
#print axioms Links.reservation
#print axioms Links.publish
#print axioms Links.collect
end Makoto.S1.Cooperative.Lifecycle.Windows
