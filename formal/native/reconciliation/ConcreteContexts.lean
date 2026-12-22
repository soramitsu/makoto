import ConcreteInteraction

/- Finite experiments can stop even when the body runs forever.  Stop
   before issuing a call if the fuel is exhausted or the host has no
   reply.  In both cases expose the pending query and the prior world. -/
namespace NiuePay.ConcreteContexts
open NiuePay.ConcreteInteraction
set_option autoImplicit false

variable {Q R O X Y W : Type}

abbrev PartialHost (Q R W : Type) := W → Q → Option (R × W)

structure Snapshot (Q R O W : Type) where
  events : List (Q × R)
  boundary : O ⊕ Q
  world : W

def Snapshot.cons (q : Q) (r : R) (s : Snapshot Q R O W) : Snapshot Q R O W :=
  { s with events := (q,r) :: s.events }

def probe (b : Body Q R O X) (h : PartialHost Q R W) :
    Nat → X → W → Snapshot Q R O W
  | 0, x, w => ⟨[],observe b x [],w⟩
  | n+1, x, w => match b x with
    | .inl o => ⟨[],.inl o,w⟩
    | .inr (q,k) => match h w q with
      | none => ⟨[],.inr q,w⟩
      | some (r,v) => (probe b h n (k r) v).cons q r

def total (h : Host Q R W) : PartialHost Q R W := fun w q => some (h w q)

def tape : PartialHost Q R (List R) := fun rs _ =>
  match rs with
  | [] => none
  | r::tail => some (r,tail)

def Contextual (b : Body Q R O X) (c : Body Q R O Y) (x : X) (y : Y) : Prop :=
  ∀ (U : Type) (h : PartialHost Q R U) (n : Nat) (w : U),
    probe b h n x w = probe c h n y w

variable {b : Body Q R O X} {c : Body Q R O Y} {x : X} {y : Y}
    {h : Host Q R W} {w v : W} {t : List (Q × R)} {o : O}

theorem budget (h : PartialHost Q R W) (n : Nat) :
    (probe b h n x w).events.length ≤ n := by
  induction n generalizing x w with
  | zero => simp [probe]
  | succ n ih =>
    rw [probe]
    split
    · simp
    · split
      · simp
      · simp only [Snapshot.cons, List.length_cons, Nat.succ_le_succ_iff]
        exact ih

/-- Replaying a fixed reply list needs no state beyond the unconsumed suffix. -/
theorem tapeBoundary (rs : List R) :
    (probe b tape rs.length x rs).boundary = observe b x rs := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    cases step : b x with
    | inl o => simp [probe,observe,step]
    | inr pair =>
      obtain ⟨q,k⟩ := pair
      simpa only [List.length_cons, probe, step, tape, Snapshot.cons, observe] using ih (x := k r)

theorem environments (agree : Agrees b c x y) : Contextual b c x y := by
  intro U host n u
  induction n generalizing x y u with
  | zero => simp only [probe, agree []]
  | succ n ih =>
    have pair := stepLaw b c x y agree
    cases s : b x with
    | inl a =>
      cases d : c y with
      | inl e =>
        simp only [s,d] at pair
        simp [probe,s,d,pair]
      | inr r => simp [s,d] at pair
    | inr r =>
      obtain ⟨q,k⟩ := r
      cases d : c y with
      | inl e => simp [s,d] at pair
      | inr r' =>
        obtain ⟨q',k'⟩ := r'
        simp only [s,d] at pair
        obtain ⟨rfl,next⟩ := pair
        cases response : host u q with
        | none => simp [probe,s,d,response]
        | some rv =>
          obtain ⟨r,v⟩ := rv
          simp only [probe,s,d,response,ih (next r)]

/-- Equality under every finite experiment is precisely agreement on all
    finite reply histories.  Even a discrepancy at an unanswered query
    is detected by a host serving a single finite tape of replies. -/
theorem contextual : Contextual b c x y ↔ Agrees b c x y := by
  constructor
  · intro eq rs
    rw [← tapeBoundary, ← tapeBoundary, eq]
  · exact environments

theorem separates (different : ¬ Agrees b c x y) :
    ∃ rs : List R, (probe b tape rs.length x rs).boundary ≠
                   (probe c tape rs.length y rs).boundary := by
  apply Classical.byContradiction
  intro h
  apply different
  intro rs
  apply Classical.byContradiction
  intro ne
  exact h ⟨rs,by simpa only [tapeBoundary] using ne⟩

/-- For a total host, termination by the fuel limit and the exact observed
    trace are equivalent to a completed run with that length bound. -/
theorem complete (n : Nat) :
    probe b (total h) n x w = ⟨t,.inl o,v⟩ ↔ Runs b h x w t o v ∧ t.length ≤ n := by
  induction n generalizing x w t with
  | zero =>
    constructor
    · intro eq
      cases s : b x with
      | inl a =>
        simp [probe, observe, s] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ⟨.stop s, Nat.le_refl _⟩
      | inr r => simp [probe,observe,s] at eq
    · rintro ⟨run,bound⟩
      cases run with
      | stop done => simp [probe,observe,done]
      | ask => simp at bound
  | succ n ih =>
    constructor
    · intro eq
      cases s : b x with
      | inl a =>
        simp [probe,s] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ⟨.stop s, Nat.zero_le _⟩
      | inr r =>
        obtain ⟨q,k⟩ := r
        obtain ⟨reply,u,service⟩ : ∃ r v, h w q = (r,v) := ⟨_,_,rfl⟩
        simp only [probe,s,total,service] at eq
        cases res : probe b (total h) n (k reply) u with
        | mk tail endAt final =>
          rw [res] at eq
          cases eq
          obtain ⟨run,bound⟩ := (ih (x := k reply) (w := u)).mp res
          exact ⟨.ask s service run,Nat.succ_le_succ bound⟩
    · rintro ⟨run,bound⟩
      cases run with
      | stop done => simp [probe,done]
      | ask step service rest =>
        have finished := ih.mpr ⟨rest, Nat.le_of_succ_le_succ bound⟩
        simp only [probe,step,total,service,finished,Snapshot.cons]

def Diverges (b : Body Q R O X) (h : Host Q R W) (x : X) (w : W) : Prop :=
  ¬ ∃ t o v, Runs b h x w t o v

theorem divergence (agree : Agrees b c x y) :
    Diverges b h x w ↔ Diverges c h y w := by
  have reverse : Agrees c b y x := fun rs => (agree rs).symm
  constructor
  · rintro d ⟨t,o,v,run⟩
    exact d ⟨t,o,v,universal reverse run⟩
  · rintro d ⟨t,o,v,run⟩
    exact d ⟨t,o,v,universal agree run⟩

/-- A total host cannot leave a pending query before the allotted
    number of replies has actually been consumed. -/
theorem pending {q : Q} {n : Nat}
    (asked : (probe b (total h) n x w).boundary = .inr q) :
    (probe b (total h) n x w).events.length = n := by
  induction n generalizing x w with
  | zero => rfl
  | succ n ih =>
    cases step : b x with
    | inl o => simp [probe, step] at asked
    | inr pair =>
      obtain ⟨a,k⟩ := pair
      obtain ⟨r,u,reply⟩ : ∃ r u, h w a = (r,u) := ⟨_,_,rfl⟩
      simp only [probe,step,total,reply,Snapshot.cons] at asked ⊢
      exact congrArg Nat.succ (ih asked)

/-- Nontermination in this total step model is exactly the ability
    to observe an unanswered query after every finite number of replies. -/
theorem unbounded : Diverges b h x w ↔
    ∀ n, ∃ q, (probe b (total h) n x w).boundary = .inr q ∧
              (probe b (total h) n x w).events.length = n := by
  constructor
  · intro noRun n
    cases witness : probe b (total h) n x w with
    | mk trace answer final =>
      cases answer with
      | inl o =>
        have done := (complete n).mp witness
        exact False.elim (noRun ⟨_,_,_,done.1⟩)
      | inr q =>
        have asked : (probe b (total h) n x w).boundary = .inr q := by rw [witness]
        exact ⟨q, rfl, by simpa only [witness] using pending asked⟩
  · rintro forever ⟨trace,o,final,run⟩
    have done := (complete trace.length).mpr ⟨run,Nat.le_refl _⟩
    obtain ⟨q,asked,_⟩ := forever trace.length
    rw [done] at asked
    contradiction

#print axioms pending
#print axioms unbounded
#print axioms budget
#print axioms tapeBoundary
#print axioms environments
#print axioms contextual
#print axioms separates
#print axioms complete
#print axioms divergence
end NiuePay.ConcreteContexts
