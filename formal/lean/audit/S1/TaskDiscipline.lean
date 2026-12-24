import TaskChains

/-!
An optional local control invariant can distinguish stack positions that
hold a worker handle from those where the same bits are an ordinary value.
Neither transitions nor scheduler choice depend on this invariant.
-/

namespace Makoto.S1.Tasks.Rights

variable {Q V F : Type} {R : RightsOf Q} {r : Pool Q V} {entry : Q} {root t : Tag}
  {s : Spec Q V} {m : Machine Q V F} {X : Q → Prop}

def guarded (s : Spec Q V) (X : Q → Prop) : Spec Q V :=
  { s with frame := fun tag q => s.frame tag q ∧ X q }

def Route [DecidableEq V] (m : Machine Q V F) (X : Q → Prop) : Action Q V F → Prop
  | .next q => X q
  | .host reply k => ∀ v, reply v → X (k v)
  | .ret _ | .fault _ => True
  | .spawn _ child k => X child ∧ ∀ j, X (k j)
  | .join _ _ k | .intoInner _ _ _ k => ∀ v, X (k v)
  | .newCell _ k => ∀ j, X (k j)
  | .withLock _ _ call => ∀ v, X (call.resume v)
  | .atomic _ u op => ∀ v, X (op.commit (m.wrap u) v).1

variable [DecidableEq V]

/-- Only a local dispatcher check. The predicate X need not inspect
    other tasks or prove any global property of the scheduler. -/
def Discipline (R : RightsOf Q) (m : Machine Q V F) (X : Q → Prop) :=
  ∀ q, X q → Route m X (m.dispatch q) ∧ Transfer R m q (m.dispatch q)

theorem Route.goals {a : Action Q V F} (route : Route m X a)
    (ok : a.goals m s t) : a.goals m (guarded s X) t := by
  cases a with
  | next => exact ⟨ok,route⟩
  | host => exact fun v hv => ⟨ok v hv,route v hv⟩
  | fault | ret => exact ok
  | spawn => exact ⟨⟨ok.1,route.1⟩,⟨ok.2.1,route.2 _⟩,fun j => ⟨ok.2.2 j,route.2 _⟩⟩
  | join | intoInner => exact fun v hv => ⟨ok v hv,route v⟩
  | newCell => exact ⟨ok.1,fun j => ⟨ok.2 j,route j⟩⟩
  | withLock =>
    exact ⟨ok.pre,ok.progress,ok.callee,fun v hv pre w y hw post =>
      ⟨ok.post v hv pre w y hw post,route y⟩⟩
  | atomic _ _ op =>
    cases op with
    | load => exact fun v hv => ⟨ok v hv,route v⟩
    | store value => exact ⟨ok.1,ok.2,route value⟩
    | swap => exact ⟨ok.1,fun v hv => ⟨ok.2 v hv,route v⟩⟩
    | compareExchange | fetchAddWrap =>
      exact ⟨ok.1,ok.2.1,fun v hv => ⟨ok.2.2 v hv,route v⟩⟩

theorem Discipline.goals (localRules : Discipline R m X) (all : AllGoals m s) :
    AllGoals m (guarded s X) :=
  fun _ q h => (localRules q h.2).1.goals (all _ _ h.1)

theorem Discipline.policy (localRules : Discipline R m X) :
    Policy R m (guarded s X) :=
  fun _ q h => (localRules q h.2).2

def Complete (R : RightsOf Q) (m : Machine Q V F) (s : Spec Q V) (root : Tag) :
    State Q V F → Prop
  | .running pool =>
      SafeProgress R m s root (.running pool) ∧ (∀ i, ¬Chain m pool i i) ∧
      ∀ i, Live pool i → Enabled m pool i ∨ ∃ j, Chain m pool i j ∧ Enabled m pool j
  | out => SafeProgress R m s root out

theorem Discipline.complete (localRules : Discipline R m X) (all : AllGoals m s)
    (responsive : Responsive m s) (init : s.frame root entry) (control : X entry)
    (empty : Empty R entry) {out : State Q V F}
    (run : Reachable m (initial root entry) out) :
    Complete R m s root out := by
  have ready : Responsive m (guarded s X) := fun t q h => responsive t q h.1
  have startOK : (guarded s X).frame root entry := ⟨init,control⟩
  have goals := localRules.goals all
  have safe := soundness goals localRules.policy ready startOK empty run
  cases out with
  | running =>
    exact ⟨safe,fun _ => acyclic goals localRules.policy startOK empty run,
      fun _ => dependency goals localRules.policy ready startOK empty run⟩
  | _ => exact safe

end Makoto.S1.Tasks.Rights
