import EchoPending

/-! Obligations local to one dispatch. The only way to take on
    another increment is a spawn. A counter call clears the obligation.
    No obligation checks depend on a proposed list or history. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {Q F : Type} {m : Tasks.Machine Q V F} {r u v : Pool Q V}
  {roles : Role Q} {j cell i tag n : Nat} {q : Q} {f : Site → Stmt}
  {w : Pending} {xs : List Site} {a : Site}

def sameRole (roles : Role Q) (i : Nat) (q z : Q) :=
  roles.legal i z ∧ roles.due z = roles.due q

def ordinaryStep (m : Tasks.Machine Q V F) (roles : Role Q) (j i : Nat) (q : Q) :
    Action Q V F → Prop
  | .next z => sameRole roles i q z
  | .host reply k => ∀ x, reply x → sameRole roles i q (k x)
  | .ret _ => roles.due q = false
  | .fault _ => True
  | .spawn .. => False
  | .join _ _ k => ∀ x, sameRole roles i q (k x)
  | .newCell _ k => ∀ x, sameRole roles i q (k x)
  | .intoInner l _ _ k => j ≠ l ∧ ∀ x, sameRole roles i q (k x)
  | .withLock l _ call => j ≠ l ∧ ∀ x, sameRole roles i q (call.resume x)
  | .atomic l t op => j ≠ l ∧ ∀ x, sameRole roles i q (op.commit (m.wrap t) x).1

def actor (a : Site) (i : Nat) : Prop :=
  if a = .service then i ≠ mainId else i = mainId

inductive Local (m : Tasks.Machine Q V F) (roles : Role Q) (j cell : Nat)
    (f : Site → Stmt) (i : Nat) (q : Q) : Prop where
  | other : ordinaryStep m roles j i q (m.dispatch q) → Local m roles j cell f i q
  | launch {t child k} :
      i = mainId → m.dispatch q = .spawn t child k → roles.due q = false →
      (∀ l, mainId < l → roles.legal l child ∧ roles.due child = true ∧
        roles.legal i (k (some l)) ∧ roles.due (k (some l)) = false) →
      roles.legal i (k none) → roles.due (k none) = true → Local m roles j cell f i q
  | visit (a : Site) (mu : Handle) (k : K Q) :
      actor a i → roles.due q = increments a →
      request (refs a mu (counter j cell)) cell (f a) k = some (m.dispatch q) →
      (∀ x, roles.legal i (k (dst a) (word x)) ∧ roles.due (k (dst a) (word x)) = false) →
      Local m roles j cell f i q

def Follows (m : Tasks.Machine Q V F) (roles : Role Q) (j cell : Nat) (f : Site → Stmt) :=
  ∀ i q, roles.legal i q → Local m roles j cell f i q

theorem beyond {action : Action Q V F} (allocated : j < u.cells.next)
    (step : Fire m u i tag action (.running v)) : j < v.cells.next := by
  cases step <;> first | exact allocated | exact Nat.lt_succ_of_lt allocated

theorem independent {action : Action Q V F} (allocated : j < u.cells.next)
    (ok : ordinaryStep m roles j i q action) :
    separate j u.cells.next action ∧ (∀ t child k, action ≠ .spawn t child k) := by
  cases action <;> simp [separate, ordinaryStep] at ok ⊢ <;>
    first | exact ok.1 | exact Nat.ne_of_lt allocated

theorem keepRights {action : Action Q V F} (valid : Tracked roles u.tasks w)
    (live : u.tasks.read i = some (.live tag q)) (ok : ordinaryStep m roles j i q action)
    (step : Fire m u i tag action (.running v)) : Tracked roles v.tasks w := by
  have keep : ∀ z, sameRole roles i q z → Tracked roles (u.resume i tag z).tasks w :=
    fun _ h => valid.keep live h.1 h.2
  cases step with
  | next => exact keep _ ok
  | host reply => exact keep _ (ok _ reply)
  | finish =>
    apply valid.retire _ (by simp)
    intro mem
    have yes := (valid.ready live).2.2.mp mem
    rw [show roles.due q = false from ok] at yes
    contradiction
  | spawnNo | spawnYes => exact False.elim ok
  | @join l t k x done =>
    have ne : l ≠ i := by rintro rfl; rw [live] at done; cases done
    exact (keep (k x) (ok x)).reap (i := l) (tag := t) (x := x)
      (by simpa [Pool.resume,Table.put,ne] using done)
  | newCell => exact keep _ (ok _)
  | intoInner | withLock | atomic => exact keep _ (ok.2 _)

theorem spawnRights {t : Nat} {child : Q} {k : Option Nat → Q}
    (valid : Tracked roles u.tasks w) (live : u.tasks.read mainId = some (.live tag q))
    (clear : roles.due q = false)
    (yes : ∀ l, mainId < l → roles.legal l child ∧ roles.due child = true ∧
      roles.legal mainId (k (some l)) ∧ roles.due (k (some l)) = false)
    (no : roles.legal mainId (k none)) (owed : roles.due (k none) = true)
    (step : Fire m u mainId tag (.spawn t child k) (.running v)) :
    Tracked roles v.tasks (reserve u.tasks.next v.tasks.next :: w) := by
  cases step with
  | spawnNo =>
    have absent := (valid.ready live).2.2
    simp [owner,clear] at absent
    simp only [reserve,Pool.resume,Table.put,ite_true]
    exact valid.resume live no (by simp [owner,owed]) (List.nodup_cons.mpr ⟨absent,valid.unique⟩)
      (by intro x ne; simp [owner] at ne; simp [ne])
  | spawnYes =>
    obtain ⟨legal,due,resume,free⟩ := yes _ valid.fresh
    have parent := valid.keep live resume (free.trans clear.symm)
    have add := parent.child (tag := t) (z := child) legal due
    simpa [reserve,Pool.resume,Table.put,Table.push] using add

#print axioms spawnRights
#print axioms keepRights
end Makoto.S1.EchoCounter
