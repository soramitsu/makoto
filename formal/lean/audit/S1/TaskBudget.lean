import TaskProgress

/-! Sum the remaining allowances of all live threads. Worker results
    have no remaining steps. A spawn must cover both new allowances,
    even if a parent never reaps the worker. -/
namespace Makoto.S1.Tasks.Bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {Q V F : Type} {m : Machine Q V F} {s : Spec Q V} {root tag : Tag}
  {pay : Q → Nat} {i n : Nat} {r : Pool Q V} {q : Q} {out : State Q V F}

def value (pay : Q → Nat) : Option (Thread Q V) → Nat
  | some (.live _ q) => pay q
  | _ => 0

def total (pay : Q → Nat) (h : Table (Thread Q V)) : Nat → Nat
  | 0 => 0
  | n+1 => total pay h n + value pay (h.read n)

def remaining (pay : Q → Nat) : State Q V F → Nat
  | .running r => total pay r.tasks r.tasks.next
  | _ => 0

variable {h : Table (Thread Q V)} {x : Option (Thread Q V)}

theorem outside (ge : n ≤ i) : total pay (h.put i x) n = total pay h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have below : n ≠ i := by omega
    rw [total,total,ih (by omega)]
    simp [Table.put,below]

theorem inside (lt : i < n) :
    total pay (h.put i x) n + value pay (h.read i) = total pay h n + value pay x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,total]
    by_cases eq : n = i
    · subst i
      rw [outside (by omega)]
      simp only [Table.put,ite_true]
      omega
    have prior := ih (by omega)
    rw [show (h.put i x).read n = h.read n by simp [Table.put,eq]]
    omega

theorem push {t : Thread Q V} :
    total pay (h.push t) (h.push t).next =
      total pay h h.next + value pay (some t) := by
  have same (n : Nat) : total pay (h.push t) n = total pay (h.put h.next (some t)) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,total,ih]; rfl
  change total pay (h.push t) (h.next+1) = _
  rw [same,total,outside (Nat.le_refl _)]
  simp [Table.put]

theorem erase : total pay (h.put i none) h.next ≤ total pay h h.next := by
  rcases Nat.lt_or_ge i h.next with lt | ge
  · have eq := inside (h := h) (pay := pay) (x := none) lt
    rw [show value pay (V := V) none = 0 by rfl] at eq
    omega
  · rw [outside ge]; exact Nat.le_refl _

theorem initialCost :
    remaining pay (initial (V := V) (F := F) root q) = pay q := by
  simp only [initial,remaining]
  rw [push]
  exact Nat.zero_add _

variable [DecidableEq V]

def spends (m : Machine Q V F) (pay : Q → Nat) (q : Q) : Action Q V F → Prop
  | .next z => pay z < pay q
  | .host ok k => ∀ v, ok v → pay (k v) < pay q
  | .fault _ | .ret _ => True
  | .spawn _ child k =>
    pay (k none) < pay q ∧ ∀ j, pay (k (some j)) + pay child < pay q
  | .join _ _ k | .intoInner _ _ _ k => ∀ v, pay (k v) < pay q
  | .newCell _ k => ∀ j, pay (k j) < pay q
  | .withLock _ _ call => ∀ v, pay (call.resume v) < pay q
  | .atomic _ t op => ∀ v, pay (op.commit (m.wrap t) v).1 < pay q

def ranked (m : Machine Q V F) (s : Spec Q V) (pay : Q → Nat) :=
  ∀ tag q, s.frame tag q → 0 < pay q ∧ spends m pay q (m.dispatch q)

theorem fire {a : Action Q V F} (active : r.tasks.read i = some (.live tag q))
    (lt : i < r.tasks.next) (pos : 0 < pay q)
    (cost : spends m pay q a) (run : Fire m r i tag a out) :
    remaining pay out < total pay r.tasks r.tasks.next := by
  have eq (x : Option (Thread Q V)) :
      total pay (r.tasks.put i x) r.tasks.next + pay q =
        total pay r.tasks r.tasks.next + value pay x := by
    have balance := inside (h := r.tasks) (pay := pay) (x := x) lt
    rw [active] at balance
    exact balance
  have step (z : Q) (lower : pay z < pay q) :
      total pay (r.resume i tag z).tasks r.tasks.next < total pay r.tasks r.tasks.next := by
    have balance := eq (some (.live tag z))
    change total pay (r.resume i tag z).tasks r.tasks.next + pay q =
      total pay r.tasks r.tasks.next + pay z at balance
    omega
  have live : 0 < total pay r.tasks r.tasks.next := by
    have balance := eq none
    rw [show value pay (V := V) none = 0 by rfl] at balance
    omega
  cases run with
  | next => exact step _ cost
  | host ok => exact step _ (cost _ ok)
  | fault | exit | lockFault => exact live
  | @finish v worker =>
    have balance := eq (some (.done tag v))
    rw [show value pay (V := V) (some (.done tag v)) = 0 by rfl] at balance
    exact show total pay (r.tasks.put i (some (.done tag v))) r.tasks.next <
      total pay r.tasks r.tasks.next from by omega
  | spawnNo => exact step _ cost.1
  | @spawnYes t child k =>
    let z := k (some r.tasks.next)
    let h := (r.resume i tag z).tasks
    change total pay (h.push (.live t child)) (h.push (.live t child)).next < _
    rw [push]
    have balance : total pay h h.next + pay q = total pay r.tasks r.tasks.next + pay z :=
      eq (some (.live tag z))
    have lower : pay z + pay child < pay q := cost.2 _
    change total pay h h.next + pay child < _
    omega
  | @join j t k v done =>
    exact Nat.lt_of_le_of_lt (erase (i := j) (h := (r.resume i tag (k v)).tasks))
      (step _ (cost v))
  | newCell | intoInner | withLock | atomic => exact step _ (cost _)

#print axioms fire
end Makoto.S1.Tasks.Bound
