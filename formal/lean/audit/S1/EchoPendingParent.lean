import EchoPendingMachine

/-! The parent can have a stale sample while another worker runs.
    Only a lower bound on completed increments survives that switch.
    In unlimited mode accepted saturates and shutdown is unreachable. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {u v : ServicePool} {limit n l j cell i tag t c : Nat} {q z : Frame}
  {g : Func} {f : Site → Stmt} {xs : List Site} {w : Pending} {a : Site}

def Closed (limit n : Nat) := limit ≠ 0 ∧ n = limit

def Position (limit n c : Nat) : Frame → Prop
  | .accept l | .refused l => l = min n ceiling ∧ (limit = 0 ∨ n ≤ limit)
  | .fork l => l = min (n+1) ceiling ∧ (limit = 0 ∨ n < limit)
  | .poll l | .park l => Closed limit n ∧ l = n
  | .test l v => Closed limit n ∧ l = n ∧ ∃ b : Nat, b ≤ c ∧ v = word b
  | .stop => Closed limit n ∧ n ≤ c
  | _ => False

def Parent (limit n c : Nat) (u : ServicePool) :=
  mainId < u.tasks.next ∧ ∃ t q, u.tasks.read mainId = some (.live t q) ∧ Position limit n c q

theorem Parent.atMain (p : Parent limit n c u) (live : u.tasks.read mainId = some (.live tag q)) :
    Position limit n c q := by
  obtain ⟨_,t,z,read,pos⟩ := p
  rw [live] at read
  cases read
  exact pos

theorem later {b : Nat} (le : c ≤ b) (pos : Position limit n c q) : Position limit n b q := by
  cases q <;> simp only [Position] at * <;> try exact pos
  · obtain ⟨closed,rfl,d,bound,rfl⟩ := pos
    exact ⟨closed,rfl,d,Nat.le_trans bound le,rfl⟩
  · exact ⟨pos.1,Nat.le_trans pos.2 le⟩

theorem Parent.set (p : Parent limit n c u) {n' c' : Nat}
    (size : u.tasks.next ≤ v.tasks.next) (read : v.tasks.read mainId = some (.live t z))
    (pos : Position limit n' c' z) : Parent limit n' c' v :=
  ⟨Nat.lt_of_lt_of_le p.1 size,t,z,read,pos⟩

theorem resumed (p : Parent limit n c u) (pos : Position limit n c q) :
    Parent limit n c (u.resume mainId t q) :=
  p.set (Nat.le_refl _) (t := t) (by simp [Pool.resume,Table.put]) pos

theorem nextAccepted (bound : limit ≤ ceiling) (pos : Position limit n c (.accept l))
    (stop : closing limit l = true) : Position limit n c (.poll l) := by
  simp only [Position] at pos
  simp only [closing,decide_eq_true_eq] at stop
  unfold Position Closed
  omega

theorem nextFork (bound : limit ≤ ceiling) (pos : Position limit n c (.accept l))
    (go : ¬closing limit l = true) : Position limit n c (.fork (increment l)) := by
  simp only [Position] at pos
  simp only [closing,decide_eq_true_eq] at go
  simp only [Position,increment]
  split <;> omega

theorem branchFromSample {x : V} (pos : Position limit n c (.test l x)) (g : Func) :
    Position limit n c (if checkLoad g l x then .stop else .park l) := by
  obtain ⟨closed,rfl,b,le,rfl⟩ := pos
  rw [tested]
  split
  · rename_i ok
    simp only [decide_eq_true_eq] at ok
    exact ⟨closed,by omega⟩
  · exact ⟨closed,rfl⟩

theorem outsideMain (p : Parent limit n c u) (ne : i ≠ mainId)
    {action : ServiceAction} (plain : ∀ t child k, action ≠ .spawn t child k)
    (run : Fire (service g limit j cell) u i tag action (.running v)) : Parent limit n c v := by
  obtain ⟨fresh,t,z,read,pos⟩ := p
  have diff := Ne.symm ne
  cases run with
  | spawnNo | spawnYes => exact False.elim (plain _ _ _ rfl)
  | @join l a k x done =>
    have other : mainId ≠ l := by rintro rfl; rw [read] at done; cases done
    exact ⟨fresh,t,z,by simp [Pool.resume,Table.put,diff,other,read],pos⟩
  | _ => exact ⟨fresh,t,z,by simp [Pool.resume,Pool.replaceCell,Table.put,diff,read],pos⟩

theorem ordinaryParent (bound : limit ≤ ceiling) (p : Parent limit n c u)
    (live : u.tasks.read i = some (.live tag q))
    (sep : separate j u.cells.next (dispatch g limit j cell q))
    (plain : ∀ t child k, dispatch g limit j cell q ≠ .spawn t child k)
    (run : Fire (service g limit j cell) u i tag (dispatch g limit j cell q) (.running v)) :
    Parent limit n c v := by
  by_cases eq : i = mainId
  · subst i
    have pos := p.atMain live
    cases q with
    | accept l =>
      simp only [dispatch] at run
      split at run
      · rename_i stop
        cases run
        exact resumed p (nextAccepted bound pos stop)
      · rename_i go
        cases run with
        | @host _ _ x _ =>
          rcases choose l x with e | e <;> rw [e]
          · exact resumed p pos
          · exact resumed p (nextFork bound pos go)
    | fork => exact False.elim (plain _ _ _ rfl)
    | test l x =>
      cases run
      exact resumed p (branchFromSample pos g)
    | park =>
      cases run
      exact resumed p pos
    | stop =>
      cases run with
      | finish worker => exact False.elim (worker rfl)
    | refused | poll => exact False.elim (sep rfl)
    | serve | notify | done => exact False.elim pos
  · exact outsideMain p eq plain run

#print axioms ordinaryParent
end Makoto.S1.EchoCounter
