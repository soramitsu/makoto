import TaskChains

/-!
A parent transfers an old worker to a new child, which may do the same
again. Allocation failure keeps the worker in the parent. Also check the
effect of dropping ownership, response, separation and consumption rules.
-/

namespace Makoto.S1.Tasks.Rights.Controls

inductive Work where
  | launch (n : Nat)
  | delegate (n j : Nat)
  | wait (j : Nat)
  | finish

def applyFor (n : Nat) : Option TaskId → Work
  | none => .finish
  | some j => .delegate n j

def inheritOrWait (old : Nat) : Option TaskId → Work
  | none => .wait old
  | some j => .wait j

def dispatch : Work → Action Work Nat Unit
  | .launch n => .spawn 8 .finish (applyFor n)
  | .delegate (n+1) j => .spawn 8 (.delegate n j) (inheritOrWait j)
  | .delegate 0 j | .wait j => .join j 8 (fun _ => .finish)
  | .finish => .ret 1

def handoff : Machine Work Nat Unit := ⟨dispatch,fun _ x _ => x⟩

def owns : RightsOf Work
  | .delegate _ j | .wait j => fun x => x = .worker j 8
  | _ => fun _ => False

def permissive (Q : Type) : Spec Q Nat := ⟨fun _ _ => True,fun _ _ => True,fun _ _ => True⟩

theorem obligations : AllGoals handoff (permissive Work) := by
  intro t q _
  cases q with
  | delegate n =>
    cases n with
    | zero => exact fun _ _ => trivial
    | succ => exact ⟨trivial,trivial,fun _ => trivial⟩
  | launch => exact ⟨trivial,trivial,fun _ => trivial⟩
  | wait => exact fun _ _ => trivial
  | finish => trivial

theorem local_rules : Policy owns handoff (permissive Work) := by
  intro t q _
  cases q with
  | launch =>
    exact ⟨fun _ h => h,fun _ h => h,fun _ _ =>
      ⟨fun _ h => .inr h,fun _ _ _ h => False.elim h⟩⟩
  | delegate n old =>
    cases n with
    | zero => exact ⟨rfl,fun _ _ h => False.elim h⟩
    | succ n =>
      refine ⟨fun _ h => h,fun _ h => h,?_⟩
      intro fresh unused
      refine ⟨fun _ h => .inr h,?_⟩
      intro x y left right eq
      change x = .worker fresh 8 at left
      change y = .worker old 8 at right
      subst x y
      change Key.worker fresh = Key.worker old at eq
      cases eq
      exact False.elim (unused 8 rfl)
  | wait => exact ⟨rfl,fun _ _ h => False.elim h⟩
  | finish => trivial

theorem responds : Responsive handoff (permissive Work) := by
  intro t q _
  cases q with
  | delegate n => cases n <;> trivial
  | _ => trivial

theorem arbitrary_depth (n : Nat) {out : State Work Nat Unit}
    (run : Reachable handoff (initial 8 (.launch n)) out) :
    SafeProgress owns handoff (permissive Work) 8 out :=
  soundness (entry := .launch n) obligations local_rules responds trivial (show Empty owns (.launch n) from fun _ h => h) run

/-- The actual join graph is 1 → 3 → 2. Ordering by task id would have
    rejected this legal transfer. -/
theorem reverse_edge :
    ∃ r, Reachable handoff (initial 8 (.launch 1)) (.running r) ∧
      Waits handoff r 1 3 ∧ Waits handoff r 3 2 ∧ Enabled handoff r 2 := by
  refine ⟨_, .step (.step .refl (.schedule (i := 1) (t := 8) (q := .launch 1) rfl .spawnYes))
    (.schedule (i := 1) (t := 8) (q := .delegate 1 2) rfl .spawnYes), ?_, ?_, ?_⟩
  · exact ⟨8,.wait 3,8,fun _ => .finish,.delegate 0 2,rfl,rfl,rfl⟩
  · exact ⟨8,.delegate 0 2,8,fun _ => .finish,.finish,rfl,rfl,rfl⟩
  · exact ⟨8,.finish,_,rfl,.finish (by decide)⟩

def forged : Machine Unit Nat Unit :=
  ⟨fun _ => .join 2 8 (fun _ => ()),fun _ x _ => x⟩

def initialPool : Pool Unit Nat := ⟨Table.empty.push (.live 8 ()),Table.empty⟩

theorem forged_stalls :
    AllGoals forged (permissive Unit) ∧ Responsive forged (permissive Unit) ∧
    (¬∃ out, Step forged (.running initialPool) out) ∧
    ¬∃ R, Policy R forged (permissive Unit) ∧ Empty R () := by
  refine ⟨fun _ _ _ _ _ => trivial,fun _ _ _ => trivial,?_,?_⟩
  · rintro ⟨_,step⟩
    cases step with
    | schedule _ fire =>
      have handles := (fire_iff.mp ⟨_,fire⟩).1
      rcases handles with ⟨_,read⟩ | ⟨_,read⟩ <;>
        simp [initialPool,Table.push,Table.put,Table.empty] at read
  · rintro ⟨_,policy,empty⟩
    exact empty _ (policy 8 () trivial).1

def silent : Machine Unit Nat Unit :=
  ⟨fun _ => .host (fun _ => False) (fun _ => ()),fun _ x _ => x⟩

theorem silent_stalls :
    AllGoals silent (permissive Unit) ∧
    Policy (fun _ _ => False) silent (permissive Unit) ∧
    Blocked silent initialPool ∧ ¬∃ out, Step silent (.running initialPool) out := by
  refine ⟨fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ h => h,
    ⟨1,8,(),fun _ => False,fun _ => (),rfl,rfl,fun ⟨_,h⟩ => h⟩,?_⟩
  rintro ⟨_,step⟩
  cases step with
  | schedule _ fire =>
    have ready := (fire_iff.mp ⟨_,fire⟩).2.1
    exact ready (fun ⟨_,h⟩ => h)

theorem duplicate (j : Nat) : ¬Apart owns (.wait j) (.delegate 0 j) :=
  fun h => (h (.worker j 8) (.worker j 8) rfl rfl rfl).1 trivial

theorem reused (j : Nat) :
    ¬Transfer owns handoff (.wait j) (.join j 8 (fun _ => .wait j)) :=
  fun h => (h.2 1 (.worker j 8) rfl).2 rfl

def single : RightsOf Ticket := fun held x => x = held

theorem shared (i t : Nat) (kind : Kind) :
    Apart single (.cell i kind t false) (.cell i kind t false) := by
  rintro _ _ rfl rfl _
  simp [Ticket.exclusive]

theorem exclusive (i t u : Nat) (kind kind' : Kind) :
    ¬Apart single (.cell i kind t true) (.cell i kind' u false) :=
  fun h => (h _ _ rfl rfl rfl).1 rfl

theorem destroy_shared (i t : Nat) (kind : Kind) (m : Machine Ticket Nat Unit)
    (k : Nat → Ticket) :
    ¬Transfer single m (.cell i kind t false) (.intoInner i kind t k) := by
  intro rule
  have bad : Ticket.cell i kind t true = .cell i kind t false := rule.1
  cases bad

end Makoto.S1.Tasks.Rights.Controls
