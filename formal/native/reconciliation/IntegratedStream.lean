import IntegratedStart

/-! The generated loop can be run one block at a time, including
    requests that signal a fault after changing the state. -/
namespace NiuePay.IntegratedStream
open IntegratedCursor IntegratedStage IntegratedMemory IntegratedStart
set_option autoImplicit false

inductive Result (σ ε : Type) where
  | returned (state : σ)
  | raised (reason : ε) (state : σ)
  | cutoff
  | assertion
  deriving Repr

variable {σ ε : Type}

abbrev Driver (σ ε : Type) := Request → σ → Result σ ε

def resume (r : Result σ ε) (k : σ → Result σ ε) : Result σ ε :=
  match r with
  | .returned s => k s
  | .raised e s => .raised e s
  | .cutoff => .cutoff
  | .assertion => .assertion

def perform (d : Driver σ ε) : List Request → σ → Result σ ε
  | [], s => .returned s
  | a::as, s => resume (d a s) (perform d as)

theorem chain (d : Driver σ ε) (a b : List Request) (s : σ) :
    perform d (a ++ b) s = resume (perform d a s) (perform d b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x xs ih => cases h : d x s <;> simp [perform,resume,h,ih]

def emitted (p : Plan) (c : Config) (d : Driver σ ε) : Nat → Head → σ → Result σ ε
  | 0, h, t => if live p h.remaining then .cutoff else perform d (finish p c h) t
  | fuel+1, h, t =>
    if live p h.remaining then
      let b := selected p
      if safe p h b then
        let h' := advance p h b
        resume (perform d (requests p c h b ++ update p c h') t)
          (emitted p c d fuel h')
      else .assertion
    else perform d (finish p c h) t

theorem streaming (p : Plan) (c : Config) (d : Driver σ ε)
    (s : Span) (n fuel : Nat) (ok : Good p s n) (enough : n ≤ fuel) (t : σ) :
    emitted p c d fuel (encode p s n) t = perform d (logical p c n s).1 t := by
  induction n generalizing s fuel t with
  | zero => cases fuel <;> simp [emitted,done,logical]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [emitted,(ready p s n ok).1,chosen,checked p s n ok,↓reduceIte,
        step p s n ok,single p c s n ok,logical]
      rw [chain d (_ ++ _)]
      exact congrArg (resume _) (funext (ih _ fuel (continued p s n ok) (by omega)))

theorem prepared (i : Input) (ok : Valid i) (data : Byte) (flags : Tag) (d : Driver σ ε)
    (fuel : Nat) (enough : rounds i ≤ fuel) (t : σ) :
    emitted (plan i) ⟨false,data,flags⟩ d fuel (issued i (prepare i).total) t =
      perform d (logical (plan i) ⟨false,data,flags⟩ (rounds i) (start i)).1 t := by
  rw [← mainHead i ok,streaming _ _ _ _ _ _ (good i ok) enough]

def Returns (d : Driver σ ε) : Prop :=
  ∀ q s, (∃ t, d q s = .returned t) ∨ ∃ e t, d q s = .raised e t

theorem complete (d : Driver σ ε) (ops : List Request) (t : σ) (total : Returns d) :
    (∃ u, perform d ops t = .returned u) ∨ ∃ e u, perform d ops t = .raised e u := by
  induction ops generalizing t with
  | nil => exact .inl ⟨t,rfl⟩
  | cons a as ih =>
    rw [perform]
    rcases total a t with ⟨u,h⟩ | ⟨e,u,h⟩
    · rw [h]; exact ih u
    · rw [h]; exact .inr ⟨e,u,rfl⟩

theorem fault (d : Driver σ ε) (ops : List Request) (s t : σ) (reason : ε) :
    perform d ops s = .raised reason t ↔
    ∃ (before : List Request) (q : Request) (rest : List Request) (u : σ),
      ops = before ++ q::rest ∧ perform d before s = .returned u ∧ d q u = .raised reason t := by
  constructor
  · intro failed
    induction ops generalizing s with
    | nil => contradiction
    | cons a as ih =>
      rw [perform] at failed
      cases h : d a s <;> rw [h] at failed
      · obtain ⟨before,q,rest,u,rfl,ok,bad⟩ := ih _ failed
        exact ⟨a::before,q,rest,u,rfl,by rw [perform,h]; exact ok,bad⟩
      · exact ⟨[],a,as,s,rfl,rfl,h.trans failed⟩
      · contradiction
      · contradiction
  · rintro ⟨before,q,rest,u,rfl,ok,bad⟩
    rw [chain,ok]
    simp [resume,perform,bad]

theorem terminated (p : Plan) (c : Config) (d : Driver σ ε) (total : Returns d)
    (s : Span) (n fuel : Nat) (ok : Good p s n) (enough : n ≤ fuel) (t : σ) :
    (∃ u, emitted p c d fuel (encode p s n) t = .returned u) ∨
      ∃ e u, emitted p c d fuel (encode p s n) t = .raised e u := by
  rw [streaming _ _ _ _ _ _ ok enough]
  exact complete d _ _ total

#print axioms chain
#print axioms streaming
#print axioms prepared
#print axioms complete
#print axioms fault
#print axioms terminated
end NiuePay.IntegratedStream
