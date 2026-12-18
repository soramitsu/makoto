import Generator
import Defined

/- Rules 2 §2.8 after specification expressions have been interpreted.
A binder type may be an entire dependent telescope. In that case domain
is the conjunction of its successive range and well-formedness tests. -/
namespace Makoto.S1.Ghost

variable {S V : Type}

open Defined (Clause)

structure Lemma (A : Type) where
  typed : A → Prop
  pre : A → Prop
  post : A → Prop
  checked : ∀ a, typed a → pre a → post a

inductive Block (S : Type) : Type 1 where
  | done
  | seq (a b : Block S)
  | assert (c : Clause S)
  | byProof (c : Clause S) (proof : Block S)
  | all {A : Type} (bounds : S → Prop) (domain : S → A → Prop)
      (test claim : A → Clause S) (proof : A → Block S)
  | assume (c : Clause S)
  | applyLemma {A : Type} (l : Lemma A) (actual : S → A) (defined descent : S → Prop)
  | branch (test : Clause S) (yes no : Block S)
  -- Select the payload in a match or the value of a ghost let.
  | bind {A : Type} (defined : S → Prop) (value : S → A) (body : A → Block S)

/-- Ledger check is structural. Even unreachable assumptions count. -/
def clean : Block S → Prop
  | .done | .assert _ | .applyLemma .. => True
  | .assume _ => False
  | .seq a b | .branch _ a b => clean a ∧ clean b
  | .byProof _ b => clean b
  | .bind _ _ b | .all _ _ _ _ b => ∀ v, clean (b v)

/-- What the next statement is permitted to use. The local facts of a
subsidiary proof and its opened variables are out of scope here. -/
def exports : Block S → S → Prop
  | .done, _ => True
  | .seq a b, s => exports a s ∧ exports b s
  | .assert c, s | .assume c, s | .byProof c _, s => c.value s
  | .all _ domain test claim _, s =>
    ∀ v, domain s v → (test v).value s → (claim v).value s
  | .applyLemma l actual _ _, s => l.post (actual s)
  | .branch c a b, s => (c.value s → exports a s) ∧ (¬c.value s → exports b s)
  | .bind _ value body, s => exports (body (value s)) s

/-- Forward implication contexts, with definedness checked before
using a predicate. A proof may help prove its claim, never its domain. -/
def goals : Block S → S → Prop
  | .done, _ => True
  | .seq a b, s => goals a s ∧ (exports a s → goals b s)
  | .assert c, s => c.wd s ∧ c.value s
  | .assume c, s => c.wd s
  | .byProof c proof, s => c.wd s ∧ goals proof s ∧ (exports proof s → c.value s)
  | .all bounds domain test claim proof, s =>
    bounds s ∧ ∀ v, domain s v → (test v).wd s ∧ ((test v).value s →
      (claim v).wd s ∧ goals (proof v) s ∧ (exports (proof v) s → (claim v).value s))
  | .applyLemma l actual defined descent, s =>
    defined s ∧ l.typed (actual s) ∧ l.pre (actual s) ∧ descent s
  | .branch c a b, s => c.wd s ∧ (c.value s → goals a s) ∧ (¬c.value s → goals b s)
  | .bind defined value body, s => defined s ∧ goals (body (value s)) s

/-- Direct interpretation of all checks that can be reached. Sequencing
has no implication premise and does not consult the generated facts. -/
def checks : Block S → S → Prop
  | .done, _ => True
  | .seq a b, s => checks a s ∧ checks b s
  | .assert c, s | .assume c, s => c.wd s ∧ c.value s
  | .byProof c proof, s => c.wd s ∧ checks proof s ∧ c.value s
  | .all bounds domain test claim proof, s =>
    bounds s ∧ ∀ v, domain s v → (test v).wd s ∧ ((test v).value s →
      (claim v).wd s ∧ checks (proof v) s ∧ (claim v).value s)
  | .applyLemma l actual defined descent, s =>
    defined s ∧ l.typed (actual s) ∧ l.pre (actual s) ∧ descent s ∧ l.post (actual s)
  | .branch c a b, s => c.wd s ∧ (c.value s → checks a s) ∧ (¬c.value s → checks b s)
  | .bind defined value body, s => defined s ∧ checks (body (value s)) s

theorem sound {b : Block S} {s : S} (empty : clean b) (valid : goals b s) :
    checks b s ∧ exports b s := by
  induction b with
  | done => exact ⟨trivial,trivial⟩
  | assert => exact ⟨valid,valid.2⟩
  | assume => contradiction
  | seq _ _ left right =>
    obtain ⟨checked,facts⟩ := left empty.1 valid.1
    obtain ⟨rest,more⟩ := right empty.2 (valid.2 facts)
    exact ⟨⟨checked,rest⟩,facts,more⟩
  | byProof _ _ sub =>
    obtain ⟨checked,facts⟩ := sub empty valid.2.1
    exact ⟨⟨valid.1,checked,valid.2.2 facts⟩,valid.2.2 facts⟩
  | all _ _ _ _ _ sub =>
    constructor
    · refine ⟨valid.1,fun v h => ⟨(valid.2 v h).1,?_⟩⟩
      intro test
      obtain ⟨defined,proof,conclude⟩ := (valid.2 v h).2 test
      obtain ⟨checked,facts⟩ := sub v (empty v) proof
      exact ⟨defined,checked,conclude facts⟩
    · intro v h test
      obtain ⟨_,proof,conclude⟩ := (valid.2 v h).2 test
      exact conclude (sub v (empty v) proof).2
  | applyLemma l _ _ _ =>
    obtain ⟨defn,ty,pre,dec⟩ := valid
    have post := l.checked _ ty pre
    exact ⟨⟨defn,ty,pre,dec,post⟩,post⟩
  | branch _ _ _ left right =>
    have yes := fun test => left empty.1 (valid.2.1 test)
    have no := fun test => right empty.2 (valid.2.2 test)
    exact ⟨⟨valid.1,fun t => (yes t).1,fun t => (no t).1⟩,fun t => (yes t).2,fun t => (no t).2⟩
  | bind _ _ _ sub =>
    obtain ⟨checked,facts⟩ := sub _ (empty _) valid.2
    exact ⟨⟨valid.1,checked⟩,facts⟩

theorem forward {p : Program S V} {caller : Nat × S} {b : Block S} {s : S}
    {q : Post S V} {tail : Code S V} (empty : clean b) (valid : goals b s)
    (rest : exports b s → Forward.establishes (Forward.emit p caller tail) q s) :
    Forward.establishes (Forward.emit p caller (.seq (.check (checks b)) tail)) q s := by
  obtain ⟨h,facts⟩ := sound empty valid
  rw [Forward.exact_wp,wp,wp,thenPost]
  exact ⟨h,(Forward.exact_wp _ _ _ _ _).mp (rest facts)⟩

private def truth (p : Prop) : Clause Nat := ⟨fun _ => True,fun _ => p⟩

-- Accepting an assumption under the ordinary implication rules alone
-- would let an inconsistent ledger prove a false assertion.
theorem ledger :
    ∃ b : Block Nat, goals b 0 ∧ ¬ clean b ∧ ¬ checks b 0 := by
  refine ⟨.seq (.assume (truth False)) (.assert (truth False)),?_⟩
  simp [goals,exports,truth,clean,checks]

example : ¬ clean (.branch (truth True) .done (.assume (truth False))) := fun h => h.2

example : ¬ goals (.byProof ⟨fun _ => False,fun _ => True⟩ (.assert (truth True))) 0 :=
  fun h => h.1

example (n : Nat) : goals (.all (fun _ => True) (fun s i => i < s)
    (fun i => truth (i ≠ 0)) (fun i => ⟨(fun _ => i ≠ 0),fun s => i+1 ≤ s⟩) (fun _ => .done)) n := by
  simp [goals,truth,exports]
  intros
  omega

end Makoto.S1.Ghost
