import DataErasedSnapshotRead

/-! Discharge conjunctions from checked binder ranges, guards and local
    facts. The byte entry also checks all ordinary calls, returns, and any
    additional instantiated lemma laws in the selected call closure. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Universal
open Schema Interleaved
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def parts : Term → List Term
  | .bin .and a b => parts a ++ parts b
  | x => [x]

def opposite (g : Obligation) : Bool :=
  match g.claim with
  | .not (.bin .eq a b) =>
    decide ((b = .yes ∧ a.eq .no ∈ g.hyps) ∨ (b = .no ∧ a.eq .yes ∈ g.hyps))
  | _ => false

theorem excluded [Meaning] {p : Program} {g : Obligation} (ok : opposite g = true) :
    g.Valid p := by
  intro ρ _ facts
  unfold opposite at ok
  split at ok <;> try contradiction
  rename_i a b eq
  rw [eq,Term.holdsNot,Term.holdsEq]
  rcases of_decide_eq_true ok with ⟨rfl,seen⟩|⟨rfl,seen⟩
  · have no := facts _ seen
    simp only [Term.holdsEq,noVal] at no
    simp [no]
  · have yes := facts _ seen
    simp only [Term.holdsEq,yesVal] at yes
    simp [yes]

def admits (g : Obligation) : Bool :=
  Table.decideGoal g || Snapshot.reads g || opposite g ||
    (parts g.claim).all fun t => decide (t ∈ g.hyps.flatMap parts)

def complete (rows : Table.Rows) := rows.all fun item => item.2.all admits

def verify (bs : List UInt8) (keep : Nat → Bool) (level : Nat → Nat) (fuel i : Nat) (ty : IntTy) :
    Option (Program × Func × Block) := do
  let (p,f,code,rows) ← Table.candidate bs keep level fuel i ty
  guard (complete rows)
  return (p,f,code)

variable [Meaning] {p : Program} {ρ : Valuation} {g : Obligation} {rows : Table.Rows}
    {bs : List UInt8} {keep : Nat → Bool} {level : Nat → Nat} {i fuel : Nat}
    {f : Func} {code : Block} {ty : IntTy} {x : Int}

theorem components (t : Term) : (∀ u ∈ parts t, u.holds p ρ) ↔ t.holds p ρ := by
  induction t using parts.induct with
  | case1 a b left right =>
    rw [parts,Term.holdsAnd,← left,← right]
    simp only [List.mem_append,or_imp,forall_and]
  | case2 t plain => simp [parts]

theorem valid (ok : admits g = true) : g.Valid p := by
  rcases (Bool.or_eq_true _ _).mp ok with checked|fromFacts
  · rcases (Bool.or_eq_true _ _).mp checked with prev|other
    · rcases (Bool.or_eq_true _ _).mp prev with easy|read
      · exact Table.decided easy
      · exact Snapshot.readValid read
    · exact excluded other
  intro ρ _ facts
  apply (components g.claim).mp
  intro t seen
  obtain ⟨u,mem,there⟩ := List.mem_flatMap.mp (of_decide_eq_true (List.all_eq_true.mp fromFacts t seen))
  exact (components u).mpr (facts u mem) _ there

theorem allRows (ok : complete rows = true) : Table.All p rows := by
  intro item member g inside
  exact valid (List.all_eq_true.mp (List.all_eq_true.mp ok item member) g inside)

theorem verified (ok : verify bs keep level fuel i ty = some (p,f,code))
    (range : Data.inRange ty x = true) : Table.TrueEntry bs p f code i [number x ty] := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,f,code,rows⟩,made,_,valid,rfl,rfl,rfl⟩ := ok
  exact Table.returnsTrue made (allRows valid) range

#print axioms excluded
#print axioms components
#print axioms valid
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Universal
