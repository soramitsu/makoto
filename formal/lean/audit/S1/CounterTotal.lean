import CounterCode

/-! Every accepted fragment preserves the live array relation, header
    arithmetic and the strict decrease already made by the helper. -/
namespace Makoto.S1.Counter
set_option autoImplicit false
set_option maxHeartbeats 7000000

variable {h : Shape} {n : Nat} {a : Value} {s initial : State} {q : Goal}

theorem keeps (ok : invariant n a s) {b : Value} (changed : Updated s.heap b) :
    Updated a b := by
  rcases ok.2.2.2.2 with eq|before
  · exact eq ▸ changed
  · exact before.next changed

def Ready (n : Nat) (a : Value) (k : Nat) (s : State) :=
  invariant n a s ∧ s.left < k

theorem fragments (f : Fragment) {k : Nat} (ok : Ready n a k s)
    (normal : ∀ t, Ready n a k t → q t .next)
    (jump : ∀ t, Ready n a k t → q t (.cont 0)) :
    wp (program h n a) (9,initial) (emit f) q s := by
  induction f generalizing s q with
  | done => exact normal _ ok
  | again => exact jump _ ok
  | send rest ih =>
    rw [emit,wp]
    apply send (by decide) ok.1.2.2.2.1
    intro b changed
    exact ih ⟨⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,changed.valid,.inr (keeps ok.1 changed)⟩,
      ok.2⟩ normal jump
  | choice yes no rest left right more =>
    rw [emit,wp,wp]
    exact ⟨fun _ => left ok (fun _ live => more live normal jump) jump,
           fun _ => right ok (fun _ live => more live normal jump) jump⟩
  | window rest ih =>
    rw [emit,wp,single,wp]
    refine ⟨fun _ => ?_,fun _ => ih ok normal jump⟩
    rw [wp]
    refine ⟨fun _ => ?_,fun _ => jump _ ok⟩
    rw [wp]
    apply send (by decide) ok.1.2.2.2.1
    intro b changed
    exact ih ⟨⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,changed.valid,.inr (keeps ok.1 changed)⟩,
      ok.2⟩ normal jump

theorem advance (ok : invariant n a s) (pos : positive s = true) :
    wp (program h n a) (9,initial) (update h.tail)
      (loopPost true (invariant n a) (measureOrder State.left) s q) s := by
  have yes := of_decide_eq_true pos
  obtain ⟨bound,sum,alive,_⟩ := ok.2
  rw [update,wp,helper,wp]
  refine ⟨⟨yes,by dsimp; omega,alive⟩,fun _ => ⟨rfl,show rank 10 < rank 9 by decide⟩,?_⟩
  rintro t v ⟨⟨b,changed,rfl⟩,rfl⟩
  refine ⟨show s.total + 1 < 2^16 by omega,?_⟩
  rw [thenPost,wp]
  apply assign
  apply fragments (k := s.left)
  · exact ⟨⟨ok.1,bound,show s.total+1+(s.left-1)=n by omega,changed.valid,
        .inr (keeps ok changed)⟩,show s.left-1<s.left by omega⟩
  · exact fun _ ready => ⟨ready.1,fun _ => ready.2⟩
  · exact fun _ ready => ⟨ready.1,fun _ => ready.2⟩

theorem body (live : invariant n a s) :
    wp (program h n a) (9,initial)
      (.whileDo .skip positive (update h.tail) (invariant n a) (measureOrder State.left))
      (thenPost (wp (program h n a) (9,initial) (.seq call (.ret fun z => some z.total))
        (returns (countFn h n a) initial)) (returns (countFn h n a) initial)) s := by
  refine ⟨live,?_⟩
  intro z inv
  rw [wp,wp,thenPost,wp]
  refine ⟨fun yes => advance inv yes,?_⟩
  intro no
  have zero : z.left = 0 := by simp [positive] at no; exact no
  have total : z.total = n := by simpa [zero] using inv.2.2.1
  apply send (by decide) inv.2.2.2.1
  intro b changed
  exact ⟨inv.1,total,zero,congrArg some total,keeps inv changed⟩

theorem countGoal (ok : entry n a s) :
    wp (program h n a) (9,s) (count h n a) (returns (countFn h n a) s) s := by
  rw [count,wp]
  obtain ⟨fromN,bound,ident,valid⟩ := ok
  split
  · apply send (by decide) (ident.symm ▸ valid)
    intro b after
    rw [thenPost,wp]
    apply assign
    exact body ⟨fromN,bound,by simp [start,fromN],after.valid,.inr (ident ▸ after)⟩
  · rw [wp,thenPost,wp]
    apply assign
    exact body ⟨fromN,bound,by simp [start,fromN],ident.symm ▸ valid,.inl ident⟩

theorem goals (h : Shape) (n : Nat) (a : Value) : AllGoals (program h n a) := by
  intro i s ok
  match i with
  | 8 => exact dispatchGoal ok
  | 9 => exact countGoal ok
  | 10 => exact stepGoal ok
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+11 => contradiction

theorem sound (h : Shape) (n : Nat) (a : Value) :
    Correct (program h n a) ∧ Observation.Progress (program h n a) :=
  let correct := Makoto.S1.sound (goals h n a)
  ⟨correct,Observation.progress correct⟩

#print axioms goals
#print axioms sound
end Makoto.S1.Counter
