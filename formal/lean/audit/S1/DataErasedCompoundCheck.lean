import DataErasedCompoundLists

/-! Derive a carrier for the supplied expression, checking both
    alternatives of a conditional. No conclusion of the lemma being
    instantiated is available in this context. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000

def formed (p : Program) (check : Test) : Test
  | ty,.ite _ a b => check ty a && check ty b
  | ty,.get elem a _ => compatible elem ty && (zero p 64 elem).isSome && check (.Slice elem) a
  | .Unit,.node .Unit .unit .nil => true
  | .Option _,.node _ .none .nil => true
  | .Option t,.node _ .some (.cons a .nil) => check t a
  | .Box t,a => check t a
  | _,_ => false

def check (p : Program) (xs : List Var) (hs : List Term) : Nat → Test
  | 0,_,_ => false
  | n+1,ty,t =>
    let smaller := check p xs hs n
    basic xs hs ty t || formed p smaller ty t || (cells ty).any fun elem => sequence smaller elem t

variable [Meaning] {p : Program} {ρ : Valuation} {xs : List Var} {hs : List Term}
    {smaller : Test}

theorem formedFit (child : SoundTest p ρ smaller) : SoundTest p ρ (formed p smaller) := by
  intro ty t ok
  unfold formed at ok
  split at ok <;> try contradiction
  · obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    rw [Term.valIte]
    split
    · exact child yes
    exact child no
  · simp only [Bool.and_eq_true] at ok
    exact convert ok.1.1 (reading ok.1.2 (child ok.2))
  · exact .unit
  · exact .none
  · exact .some (child ok)
  exact .box (child ok)

theorem sound (bound : Transfer.Bound p ρ xs) (facts : Transfer.Facts p ρ hs) (n : Nat) :
    SoundTest p ρ (check p xs hs n) := by
  induction n with
  | zero => intro _ _ ok; contradiction
  | succ n ih =>
    intro ty t ok
    simp only [check,Bool.or_eq_true,Option.any_eq_true] at ok
    rcases ok with (base|made)|⟨_,layout,good⟩
    · exact fromBasic bound facts base
    · exact formedFit ih made
    exact sequenceFit ih layout good

/-- Reuse a caller slot without altering its type or replace the binder
    by an expression with a checked carrier. -/
def binder (r : Arguments) (x : Var) : Option Var :=
  match r x.id with
  | .slot j => some {x with id := j}
  | .expression .. => none

def bindable (p : Program) (n : Nat) (goal : Obligation) (r : Arguments) (g : Obligation) :=
  g.binders.all fun x =>
    match r x.id with
    | .slot _ => true
    | .expression t _ => check p goal.binders goal.hyps n x.ty t

def onRow (goal : Obligation) (r : Arguments) (g : Obligation) : Obligation :=
  {g with
    binders := goal.binders ++ g.binders.filterMap (binder r)
    hyps := goal.hyps ++ g.hyps.map (change r)
    claim := change r g.claim}

variable {n : Nat} {goal g : Obligation} {r : Arguments}

theorem carrier (can : bindable p n goal r g = true)
    (bound : Transfer.Bound p ρ (onRow goal r g).binders)
    (facts : Transfer.Facts p ρ (onRow goal r g).hyps) {x : Var} (mem : x ∈ g.binders) :
    Fit p false x.ty (assigned p r ρ x.name) := by
  have valid := List.all_eq_true.mp can _ mem
  simp only [assigned,replace]
  cases h : r x.id with
  | slot j =>
    apply bound {x with id := j}
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨x,mem,by simp only [binder,h]⟩)
  | expression t ok =>
    simp only [h] at valid
    exact sound (fun _ m => bound _ (List.mem_append_left _ m))
      (fun _ m => facts _ (List.mem_append_left _ m)) n valid

theorem specialize (can : bindable p n goal r g = true) (valid : g.Valid p) :
    (onRow goal r g).Valid p := by
  intro ρ bound facts
  change (change r g.claim).holds p ρ
  simp only [Term.holds,meaning]
  apply valid
  · exact fun _ mem => carrier can bound facts mem
  · intro h mem
    have yes := facts _ (List.mem_append_right _ (List.mem_map_of_mem (f := change r) mem))
    simpa only [Term.holds,meaning] using yes

#print axioms formedFit
#print axioms sound
#print axioms carrier
#print axioms specialize
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
