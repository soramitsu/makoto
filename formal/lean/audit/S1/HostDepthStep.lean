import HostDepthAction

/-! The bound holds for both source and indexed cursors, with no
    restriction on conditionals, switch selection or host replies. -/
namespace Makoto.S1.Raw.Ceiling
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {cur : Cursor C} {p : Schema.Program} {d n i : Nat} {a : Advice}
  {s : Config C} {b : Budget}

theorem head {x : C} {tail : Spine C} {stmt : Stmt} {next : C}
    (top : s.live.stack = .block x :: tail)
    (ok : spine cur p d s.live.stack) (hit : cur.fetch x = some (stmt,next)) :
    allowed p d (plan p a stmt) ∧ spine cur p d (.block next :: tail) := by
  rw [top] at ok
  have read := cur.current x
  have rest : cur.rest x = stmt :: cur.rest next := by
    rw [hit,Option.map_some] at read
    cases h : cur.rest x <;> rw [h] at read <;> cases read
    rfl
  have here := ok _ List.mem_cons_self
  rw [safe,rest] at here
  obtain ⟨go,t⟩ := first here a
  exact ⟨go,cons t (fun k mem => ok k (List.mem_cons_of_mem _ mem))⟩

theorem stepOK (ok : valid cur p b.depth s) (a : Advice) :
    keeps cur p b (step cur p b a s) := by
  obtain ⟨lt,now,rest⟩ := ok
  rw [step]
  cases top : s.live.stack with
  | nil => exact ⟨by simp [dispatch,stop],lt,now,rest⟩
  | cons h tail =>
    have last : spine cur p (b.depth - (s.saved.length+1)) tail := by
      rw [top] at now
      exact fun k mem => now k (List.mem_cons_of_mem _ mem)
    cases h with
    | block x =>
      rw [dispatch]
      cases found : cur.fetch x with
      | none => exact ⟨by simp [fetch,moving],lt,last,rest⟩
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        obtain ⟨plan,updated⟩ := head (a := a) top now found
        rw [fetch]
        split
        · exact ⟨by simp,lt,now,rest⟩
        dsimp only
        split
        · exact ⟨by simp [stop],lt,updated,rest⟩
        exact action ⟨lt,updated,rest⟩ plan
    | loop l phase flag =>
      have loop : fits p (b.depth - (s.saved.length+1)) l.head ∧
          fits p (b.depth - (s.saved.length+1)) l.body :=
        now (.loop l phase flag) (by rw [top]; exact List.mem_cons_self)
      rw [dispatch]
      cases phase <;> rw [phaseStep]
      · dsimp only
        split
        · exact ⟨by simp [stop],lt,now,rest⟩
        exact ⟨by simp [moving],lt,cons (block loop.1)
          (cons (x := .loop l .head false) loop last),rest⟩
      · split
        · exact ⟨by simp [stop],lt,now,rest⟩
        split
        · exact ⟨by simp [moving],lt,cons (block loop.2)
            (cons (x := .loop l .body false) loop last),rest⟩
        exact ⟨by simp [moving],lt,last,rest⟩
      · exact ⟨by simp [moving],lt,cons (x := .loop l .top false) loop last,rest⟩

theorem sameStep {b' : Budget} (same : b'.steps = b.steps)
    (ok : valid cur p b.depth s)
    (room : ∀ x tail stmt next fid lock fold code, s.live.stack = .block x :: tail →
      cur.fetch x = some (stmt,next) → plan p a stmt = .call fid lock fold code →
      s.saved.length + 1 < b'.depth) :
    step cur p b' a s = step cur p b a s := by
  cases b with
  | mk steps d =>
    cases b' with
    | mk steps' e =>
      change steps' = steps at same
      subst steps'
      rw [step,step]
      cases top : s.live.stack with
      | nil => rfl
      | cons h tail =>
        cases h with
        | loop l phase flag => cases phase <;> rfl
        | block x =>
          rw [dispatch,dispatch]
          cases found : cur.fetch x with
          | none => rfl
          | some pair =>
            obtain ⟨stmt,next⟩ := pair
            dsimp only [fetch]
            split
            · rfl
            split
            · rfl
            cases called : plan p a stmt <;> try rfl
            rename_i fid lock fold code
            have enough := (head (a := a) top ok.2.1 found).1
            rw [called,allowed] at enough
            have left : s.saved.length+1 < e := room _ _ _ _ _ _ _ _ top found called
            have right : s.saved.length+1 < d := by
              change 0 < d - (s.saved.length+1) ∧ _ at enough
              omega
            simp [act,Nat.not_le.mpr left,Nat.not_le.mpr right]

#print axioms stepOK
#print axioms sameStep
end Makoto.S1.Raw.Ceiling
