import DataCallCapacityEffects

/-! The checked arithmetic result in the actual branch decision selects
    the only path to the push. In the other arm the vector stays intact. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Capacity
open Exchange (span byte wordTy dst)

variable (a : Input) (b : Budget)

inductive At (a : Input) (b : Budget) : Config Window → State → Prop where
  | initial : At a b (cfg 0) (state b a.initial)
  | measured : At a b (cfg 1) (state b a.measured)
  | queried : At a b (cfg 2) (state b a.queried)
  | guarded : At a b (cfg 3) (state b a.guarded)
  | spare (yes : a.room = true) : At a b (arm true 0) (state b a.guarded)
  | full (no : a.room = false) : At a b (arm false 0) (state b a.final)
  | pushed (yes : a.room = true) : At a b (arm true 1) (state b a.final)

theorem guardStep {k : Nat} (lt : k < 3) :
    (step machine p b {} (cfg k)).state = cfg (k+1) := by
  have pc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have fn : p.fns[0]? = some readCap := rfl
  have none : readCap.body = none := rfl
  rcases pc with rfl | rfl | rfl <;>
    simp [cfg,step,dispatch,machine,Raw.advance,body,fetch,locking,plan,atom,invoke,fn,none,act,stop] <;>
    split <;> rfl

theorem armStep :
    (step machine p b {} (arm true 0)).state = arm true 1 := by
  have fn : p.fns[1]? = some push := rfl
  have none : push.body = none := rfl
  simp [arm,step,dispatch,machine,Raw.advance,add,fetch,locking,plan,invoke,fn,none,act,stop]
  split <;> rfl

theorem choose {flag : Bool}
    (running : (step machine p b {condition := flag} (cfg 3)).status = .running) :
    (step machine p b {condition := flag} (cfg 3)).state = arm flag 0 := by
  simp [cfg,step,dispatch,machine,Raw.advance,body,fetch,locking,plan] at running ⊢
  split at running
  · contradiction
  · rename_i enough
    rw [if_neg enough]
    cases flag <;> rfl

theorem noLater {c : Config Window} {s : State} {d : Change}
    (pc : c = arm true 1 ∨ c = arm false 0) (go : Go machine engine p entry b c s d) : False := by
  have next := go.2.2.1
  rcases pc with rfl | rfl <;>
    simp [arm,step,dispatch,machine,Raw.advance,add,keep,fetch,locking,plan] at next <;>
    repeat' split at next
  all_goals contradiction

theorem preserve {c : Config Window} {s : State} {d : Change} (atPc : At a b c s)
    (go : Go machine engine p entry b c s d) : At a b (step machine p b d.advice c).state d.data := by
  have ok := go.1
  cases atPc with
  | initial =>
    rw [measure] at ok; cases ok
    rw [guardStep b (by decide)]
    exact .measured
  | measured =>
    rw [queried] at ok; cases ok
    rw [guardStep b (by decide)]
    exact .queried
  | queried =>
    rw [compare] at ok; cases ok
    rw [guardStep b (by decide)]
    exact .guarded
  | guarded =>
    rw [test] at ok
    cases ok
    have next := choose b (flag := a.room) go.2.2.1
    change At a b (step machine p b {condition := a.room} (cfg 3)).state (state b a.guarded)
    rw [next]
    cases which : a.room with
    | true => exact .spare which
    | false =>
      rw [← (unchanged a which).2]
      exact .full which
  | spare yes =>
    rw [pushed a b yes] at ok; cases ok
    rw [armStep]
    exact .pushed yes
  | full => exact (noLater b (.inr rfl) go).elim
  | pushed => exact (noLater b (.inl rfl) go).elim

theorem satisfies {c : Config Window} {s : State} {M : Nat → Nat}
    (inv : Inv places p M c s) (atPc : At a b c s) : Owes Sound p c s := by
  intro w k x next dst' i xs ghosts f g top found kind fn target
  cases atPc <;> cases top <;> cases found <;> cases kind <;> cases fn <;> cases target
  · refine ⟨by simp [Disjoint,duties,uses,pairs],?_⟩
    intro op vs looks back t h _
    change some HeapOp.VecCapacity = some op at h
    cases h
    exact undemanding rfl
  · rename_i yes
    exact Push.checked (w := ⟨add,0⟩) (x := ⟨.Call none (.Fn 1) args [],4,span⟩)
      (next := ⟨add,1⟩) inv rfl rfl rfl rfl rfl pushRecord ((checkedRoom a).trans (congrArg some yes))

theorem reached {c z : Config Window} {s t : State} {n : Nat}
    (atPc : At a b c s) (path : Live machine engine p entry b n c s z t) : At a b z t := by
  induction path with
  | here => exact atPc
  | more go _ ih => exact ih (preserve a b atPc go)

theorem atPush {s : State} {n : Nat}
    (path : Live machine engine p entry b n (cfg 0) (state b a.initial) (arm true 0) s) :
    s = state b a.guarded ∧ a.xs.length < a.cap ∧ Push.room s.live.store dst = some true := by
  have phase := reached a b .initial path
  cases phase with
  | spare yes => exact ⟨rfl,(returned a yes).1,(checkedRoom a).trans (congrArg some yes)⟩

theorem fullCannotPush {s : State} {n : Nat} (eq : a.xs.length = a.cap) :
    ¬ Live machine engine p entry b n (cfg 0) (state b a.initial) (arm true 0) s :=
  fun path => (Nat.lt_irrefl _ (eq ▸ (atPush a b path).2.1))

theorem invariant {c : Config Window} {s : State} {M : Nat → Nat}
    (inv : Inv places p M c s) (both : Synced b c s) (atPc : At a b c s) :
    Obliged Sound p entry b c s := by
  intro n z t path
  induction path with
  | here => exact satisfies a b inv atPc
  | @more n c z s t d go later ih =>
    have next := advance placesLend (checkedAll accepted) inv both (satisfies a b inv atPc)
      (unspent (.inl go.2.2.1)) (h := entry)
    rw [go.1] at next
    rcases next.2 with ⟨_,_,inv⟩ | ⟨done,_⟩
    · exact ih inv (synced both go) (preserve a b atPc go)
    · rw [go.2.2.1] at done; contradiction

theorem obligations {c : Config Window} {m : Store}
    (began : Begins p 2 a.values b entry c m) : Obliged Sound p entry b c (boot entry 2 m b) := by
  have pc := began.2.2.1
  have start := began.2.2.2.2
  have init : beginAt machine p 2 = some (cfg 0) := rfl
  rw [init] at pc
  rw [a.prepared] at start
  cases pc
  cases start
  exact invariant a b (entered checked began) (bootSynced began.1 began.2.2.1) .initial

#print axioms preserve
#print axioms satisfies
#print axioms atPush
#print axioms fullCannotPush
#print axioms obligations

end Capacity
end Makoto.S1.Raw.Full.Calls.Separation.Generic
