import HostProjectedRankPrice

/-! Each raw transition spends at most one tick and grows the stack by
    at most one frame. Once those operations fit, the resulting event
    is independent of the size of the remaining budgets. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

variable {b : Budget} {adv : Advice}

theorem room (s : Config Window) (op : Raw.Op) (b b' : Budget)
    (one : s.saved.length+1 < b.depth) (two : s.saved.length+1 < b'.depth) :
    Raw.act machine b s op = Raw.act machine b' s op := by
  cases op <;> first | rfl | simp [Raw.act,Nat.not_le.mpr one,Nat.not_le.mpr two]

theorem fits (time : c.ticks < b.steps) (depth : c.saved.length+1 < b.depth) :
    Raw.step machine p b adv c = Raw.step machine p (allowance c) adv c := by
  unfold Raw.step
  cases c.live.stack with
  | nil => rfl
  | cons top tail =>
    have now : ¬ c.ticks+1 > b.steps := Nat.not_lt.mpr time
    have within : ¬ c.ticks+1 > (allowance c).steps := Nat.not_lt.mpr (Nat.le_refl _)
    cases top with
    | loop l phase first =>
      cases phase <;> simp only [dispatch,phaseStep,now,within,if_false]
    | block w =>
      simp only [dispatch]
      cases machine.fetch w with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,y⟩ := pair
        simp only [Raw.fetch,now,within,if_false]
        split
        · rfl
        exact room _ _ _ _ depth (Nat.lt_succ_self _)

theorem cost (s : Config Window) (op : Raw.Op) (b : Budget) :
    let e := Raw.act machine b s op
    e.state.ticks = s.ticks ∧ e.state.saved.length ≤ s.saved.length+1 := by
  cases op <;> simp only [Raw.act] <;>
    (repeat' split) <;>
    simp [moving,stop,Config.set, *] <;> omega

theorem size (p : Schema.Program) (c : Config Window) (b : Budget) (adv : Advice) :
    let e := Raw.step machine p b adv c
    e.state.ticks ≤ c.ticks+1 ∧ e.state.saved.length ≤ c.saved.length+1 := by
  unfold Raw.step
  cases c.live.stack with
  | nil => simp [dispatch,stop]
  | cons top tail =>
    cases top with
    | loop l phase first =>
      cases phase <;> simp only [dispatch,phaseStep] <;>
        (repeat' split) <;> simp [moving,stop,Config.set]
    | block w =>
      simp only [dispatch]
      cases machine.fetch w with
      | none => simp [Raw.fetch,moving,Config.set]
      | some pair =>
        obtain ⟨stmt,y⟩ := pair
        simp only [Raw.fetch]
        split
        · simp
        split
        · simp [stop]
        exact ⟨Nat.le_of_eq (cost _ _ _).1,(cost _ _ _).2⟩

#print axioms room
#print axioms fits
#print axioms cost
#print axioms size

theorem child {b : Bool} (ok : price p (n+1) c hint = some r)
    (selected : b = true → choices hint c.live.stack = some true) :
    ∃ cost, continuation p c hint (price p n) b = some cost ∧ cost < r := by
  simp only [price,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ask,which,lo,left,rest⟩ := ok
  cases ask
  · cases rest
    cases b
    · exact ⟨_,left,Nat.lt_succ_self _⟩
    have bad := selected rfl
    rw [which] at bad
    contradiction
  simp only [if_true,Option.bind_eq_some_iff] at rest
  obtain ⟨hi,right,eq⟩ := rest
  cases eq
  cases b
  · exact ⟨_,left,Nat.lt_succ_of_le (Nat.le_max_left _ _)⟩
  · exact ⟨_,right,Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩

theorem decreases {b : Bool} (ok : price p (n+1) c hint = some r)
    (selected : b = true → choices hint c.live.stack = some true)
    (running : (next p c b).status = .running) :
    ∃ cost, price p n (next p c b).state (carry p hint c.live.stack) = some cost ∧ cost < r := by
  obtain ⟨cost,hit,lt⟩ := child ok selected
  simp only [continuation,running] at hit
  exact ⟨_,hit,lt⟩

#print axioms child
#print axioms decreases
end Makoto.S1.HostReserve.Projected.Controls
