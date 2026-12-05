import Makoto.Proof.Termination
import audit.NativeProof.MeasureSource

namespace NativeProof.Measure

private theorem conjunction (ps : List Prop) (a : Prop) :
    ps.foldl (fun r p => p ∧ r) a ↔ a ∧ ∀ p ∈ ps, p := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih => rw [List.foldl_cons, ih, List.forall_mem_cons]; exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

private theorem existsCons (p : Prop) (ps : List Prop) :
    (∃ q ∈ p :: ps, q) ↔ p ∨ ∃ q ∈ ps, q := by
  constructor
  · rintro ⟨q, h, hq⟩
    rcases List.mem_cons.mp h with e | m
    · exact Or.inl (e ▸ hq)
    · exact Or.inr ⟨q,m,hq⟩
  · rintro (h | ⟨q,m,hq⟩)
    · exact ⟨p, .head _, h⟩
    · exact ⟨q,.tail _ m,hq⟩

private theorem disjunction (ps : List Prop) (a : Prop) :
    ps.foldl (fun r p => p ∨ r) a ↔ a ∨ ∃ p ∈ ps, p := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih => rw [List.foldl_cons, ih, existsCons]; simp only [or_assoc, or_left_comm]

private theorem allParts (ps : List Prop) : grouped True And ps ↔ ∀ p ∈ ps, p := by
  unfold grouped
  have same : (∀ p ∈ ps, p) ↔ ∀ p ∈ ps.reverse, p := by simp
  rw [same]
  cases ps.reverse with
  | nil => simp
  | cons p ps => exact (conjunction ps p).trans (List.forall_mem_cons (p := fun t : Prop => t)).symm

private theorem somePart (ps : List Prop) : grouped False Or ps ↔ ∃ p ∈ ps, p := by
  unfold grouped
  have same : (∃ p ∈ ps, p) ↔ ∃ p ∈ ps.reverse, p := by simp
  rw [same]
  cases ps.reverse with
  | nil => simp
  | cons p ps => exact (disjunction ps p).trans (existsCons p ps).symm

private theorem existsMapped (f : α → Prop) (xs : List α) :
    (∃ p ∈ xs.map f, p) ↔ ∃ x ∈ xs, f x := by
  constructor
  · rintro ⟨p, member, hp⟩
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp member
    exact ⟨x,hx,eq ▸ hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨f x,List.mem_map.mpr ⟨x,hx,rfl⟩,hp⟩

theorem at_index (n : Nat) (new old : Nat → Int) : claim n new old ↔
    ∃ j < n, (∀ k < j, new k = old k) ∧ 0 ≤ old j ∧ new j < old j := by
  simp only [claim, somePart, existsMapped, allParts, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.mem_range, List.not_mem_nil, false_implies, implies_true, and_true]

/-- A fixed arity matters for well-foundedness. The order for an empty
measure has no edges. Each further component uses the prelude's Nat rank. -/
def Tuple : Nat → Type
  | 0 => Unit
  | n+1 => Nat × Tuple n

@[reducible] def order : (n : Nat) → WellFoundedRelation (Tuple n)
  | 0 => ⟨fun _ _ => False, ⟨fun _ => .intro _ fun _ h => h.elim⟩⟩
  | n+1 => Prod.lex Nat.lt_wfRel (order n)

def rank : (n : Nat) → (Nat → Int) → Tuple n
  | 0, _ => ()
  | n+1, a => ((a 0 + 1).toNat, rank n fun k => a (k+1))

theorem decreases (n : Nat) (new old : Nat → Int) (ok : claim n new old) :
    (order n).rel (rank n new) (rank n old) := by
  induction n generalizing new old with
  | zero => obtain ⟨j,h,_⟩ := (at_index _ _ _).mp ok; omega
  | succ n ih =>
    obtain ⟨j,h,pre,nonneg,less⟩ := (at_index _ _ _).mp ok
    cases j with
    | zero => exact Prod.Lex.left _ _ (Makoto.Termination.embedLast ⟨nonneg,less⟩)
    | succ j =>
      have head := pre 0 (Nat.zero_lt_succ _)
      have tail := ih (fun k => new (k+1)) (fun k => old (k+1)) ((at_index _ _ _).mpr
        ⟨j, by omega, fun k hk => pre (k+1) (by omega), nonneg, less⟩)
      change Prod.Lex _ _ (_, _) (_, _)
      rw [head]
      exact Prod.Lex.right _ tail

/-- For arbitrary source states and valuations at one fixed measure arity,
every edge justified by the generated claim belongs to a well-founded order. -/
theorem calls_wellFounded (n : Nat) (values : σ → Nat → Int) :
    WellFounded (fun a b => claim n (values a) (values b)) := by
  let mapped := invImage (fun a => rank n (values a)) (order n)
  apply Subrelation.wf (r := mapped.rel) _ mapped.wf
  exact fun {a b} h => decreases n (values a) (values b) h

end NativeProof.Measure
