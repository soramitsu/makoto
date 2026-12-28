import EchoPendingParent

/-! Synchronize the parent with successful and failed spawns. A poll
    reads exactly the word present at its scheduler step. A positive
    branch remains valid across arbitrary later worker steps. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {u v : ServicePool} {limit n l j cell i tag t c : Nat} {q z : Frame}
  {g : Func} {f : Site → Stmt} {xs : List Site} {w : Pending} {a : Site}

theorem forkParent {child : Frame} {k : Option Nat → Frame}
    (p : Parent limit n c u) (live : u.tasks.read mainId = some (.live tag q))
    (issued : dispatch g limit j cell q = .spawn t child k)
    (run : Fire (service g limit j cell) u mainId tag (dispatch g limit j cell q) (.running v)) :
    Parent limit (n+1) c v := by
  have pos := p.atMain live
  cases q with
  | accept => simp only [dispatch] at issued; split at issued <;> contradiction
  | fork l =>
    simp only [dispatch,Action.spawn.injEq] at issued
    obtain ⟨rfl,rfl,rfl⟩ := issued
    have bound : l = min (n+1) ceiling ∧ (limit = 0 ∨ n+1 ≤ limit) := pos
    cases run with
    | spawnNo =>
      exact p.set (Nat.le_refl _) (t := tag) (z := .refused l)
        (by simp [Pool.resume,Table.put,outcome]) bound
    | spawnYes =>
      have ne := Nat.ne_of_lt p.1
      exact p.set (Nat.le_succ _) (t := tag) (z := .accept l)
        (by simp [Pool.resume,Table.push,Table.put,ne,outcome]) bound
  | _ => simp [dispatch] at issued

theorem sampleFits (bound : limit ≤ ceiling) (closed : Closed limit n)
    (le : count xs ≤ n) : total xs = (count xs : Int) := by
  have fit : Fits false 64 (count xs : Int) := by
    obtain ⟨_,rfl⟩ := closed
    refine ⟨Int.natCast_nonneg _,?_⟩
    change (count xs : Int) < 18446744073709551616
    unfold ceiling at bound
    omega
  exact wrapSame fit

theorem parentOp {k : K Frame} (bound : limit ≤ ceiling) (le : count xs ≤ n)
    (pos : Position limit n (count xs) q)
    (issued : dispatch g limit j cell q = .atomic j cell (op a k)) :
    Position limit n (count (a::xs)) (k (dst a) (word (total xs))) := by
  cases q with
  | accept => simp only [dispatch] at issued; split at issued <;> contradiction
  | poll l =>
    have eq := sampleFits bound pos.1 le
    cases a <;> simp [dispatch,op,increments] at issued
    rw [← issued,eq]
    exact ⟨pos.1,pos.2,count xs,by simp [count,increments],rfl⟩
  | refused l =>
    cases a <;> simp [dispatch,op,increments] at issued
    all_goals rw [← issued]; exact pos
  | serve => exact False.elim pos
  | _ => simp [dispatch] at issued

theorem completeParent {k : K Frame} {mu : Handle} (bound : limit ≤ ceiling)
    (pos : 0 < j) (read : ∀ a, recognize (f a) = some a)
    (history : Account (service g limit j cell) (beginPool j cell) j cell f n w xs u)
    (p : Parent limit n (count xs) u) (live : u.tasks.read i = some (.live tag q))
    (call : request (F := Unit) (refs a mu (counter j cell)) cell (f a) k =
      some (dispatch g limit j cell q))
    (run : Fire (service g limit j cell) u i tag (dispatch g limit j cell q) (.running v)) :
    Parent limit n (count (a::xs)) v := by
  obtain ⟨trace,eq⟩ := balance history
  have found := (measured rfl pos read (by simp [beginPool]) trace).2
  have ran := (issued (k := k) (m := service g limit j cell) rfl found
    (identified (read a) mu cell pos)).mp ⟨_,call,run⟩
  cases ran
  by_cases same : i = mainId
  · subst i
    have act := Option.some.inj (call.symm.trans (callsAt read pos mu cell k))
    have valid := parentOp bound (by omega : count xs ≤ n) (p.atMain live) act
    exact p.set (Nat.le_refl _) continued valid
  · obtain ⟨fresh,t,z,active,ok⟩ := p
    have le : count xs ≤ count (a::xs) := by
      simp only [count,List.filter_cons]
      split <;> simp
    exact ⟨fresh,t,z,by simp [after,Pool.replaceCell,Pool.resume,Table.put,Ne.symm same,active],
      later le ok⟩

theorem synchronized (bound : limit ≤ ceiling) (pos : 0 < j)
    (read : ∀ a, recognize (f a) = some a)
    (history : Account (service g limit j cell) (beginPool j cell) j cell f n w xs u) :
    Parent limit n (count xs) u := by
  induction history with
  | start =>
    exact ⟨Nat.lt_succ_self 1,10,.accept 0,rfl,by simp [Position]⟩
  | other _ live sep plain run ih => exact ordinaryParent bound ih live sep plain run
  | launch _ live act run ih => exact forkParent ih live act run
  | complete _ _ _ prior live act run _ ih => exact completeParent bound pos read prior ih live act run

#print axioms synchronized
end Makoto.S1.EchoCounter
