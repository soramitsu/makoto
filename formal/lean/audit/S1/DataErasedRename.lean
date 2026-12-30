import DataErasedSourceProof
import DataErasedArguments

/-! Specialize a proved obligation using caller slots and checked
    integer expressions. Variable occurrences retain their types.
    The proof traverses all terms including quantifiers and matches. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

def change (r : Arguments) : Term → Term
  | .var x => replace r x
  | .int n => .int n
  | .prop b => .prop b
  | .node ty l a => .node ty l (change r a)
  | .nil => .nil
  | .cons a b => .cons (change r a) (change r b)
  | .bin op a b => .bin op (change r a) (change r b)
  | .word op w sg a b => .word op w sg (change r a) (change r b)
  | .not a => .not (change r a)
  | .neg a => .neg (change r a)
  | .bnot a => .bnot (change r a)
  | .test k a => .test k (change r a)
  | .pow a => .pow (change r a)
  | .ite c a b => .ite (change r c) (change r a) (change r b)
  | .all x ty a => .all x ty (change r a)
  | .any x ty a => .any x ty (change r a)
  | .len a => .len (change r a)
  | .get ty a i => .get ty (change r a) (change r i)
  | .set back a i v => .set back (change r a) (change r i) (change r v)
  | .fill n a => .fill n (change r a)
  | .field ty i a => .field ty i (change r a)
  | .update ty i a b => .update ty i (change r a) (change r b)
  | .isSome a => .isSome (change r a)
  | .tag ty a => .tag ty (change r a)
  | .payload ty k i a => .payload ty k i (change r a)
  | .app i a => .app i (change r a)
  | .part a i j => .part (change r a) (change r i) (change r j)
  | .loan a i j => .loan (change r a) (change r i) (change r j)
  | .splice a i j v => .splice (change r a) (change r i) (change r j) (change r v)
  | .pick ty k x s a b => .pick ty k x (change r s) (change r a) (change r b)

variable {r : Arguments} {ρ : Valuation} {p : Program}


theorem meaning [Meaning] (t : Term) : (change r t).sem p ρ = t.sem p (assigned p r ρ) := by
  induction t generalizing ρ with
  | var x => exact supplied x
  | int | prop | nil => rfl
  | all x ty a ih | any x ty a ih =>
    simp only [change,Term.sem,ih,bound]
  | node _ _ a ih | not a ih | neg a ih | bnot a ih | test _ a ih | pow a ih | len a ih
  | fill _ a ih | field _ _ a ih | isSome a ih | tag _ a ih | payload _ _ _ a ih | app _ a ih =>
    simp only [change,Term.sem,ih]
  | cons a b ia ib | bin _ a b ia ib | word _ _ _ a b ia ib | get _ a b ia ib | update _ _ a b ia ib =>
    simp only [change,Term.sem,ia,ib]
  | ite a b c ia ib ic | set _ a b c ia ib ic | part a b c ia ib ic | loan a b c ia ib ic =>
    simp only [change,Term.sem]
    rw [ia,ib,ic]
  | splice a b c d ia ib ic id =>
    simp only [change,Term.sem,ia,ib,ic,id]
  | pick ty k x s a rest is ia ir =>
    simp only [change,Term.sem,is,ia,ir,opened]

def onRow (r : Arguments) (g : Obligation) : Obligation :=
  {g with
    binders := g.binders.filterMap (binder r)
    hyps := g.hyps.map (change r)
    claim := change r g.claim}

theorem carrier [Meaning] {g : Obligation} (checks : bindable r g = true)
    (bound : ∀ y ∈ (onRow r g).binders, Fit p false y.ty (ρ y.name))
    {x : Var} (mem : x ∈ g.binders) : Fit p false x.ty (assigned p r ρ x.name) := by
  have valid := List.all_eq_true.mp checks _ mem
  simp only [assigned,replace]
  cases e : r x.id with
  | slot i =>
    apply bound {x with id := i}
    exact List.mem_filterMap.mpr ⟨x,mem,by simp only [binder,e]⟩
  | number t ok =>
    simp only [e,allows] at valid
    obtain ⟨n,eq⟩ := integer (p := p) (ρ := ρ) ok
    simp only [Term.val,eq]
    cases ty : x.ty <;> simp only [ty] at valid <;> first
      | contradiction
      | exact .int (by simp)
      | exact .math

theorem renamed [Meaning] {g : Obligation} (checks : bindable r g = true)
    (ok : g.Valid p) : (onRow r g).Valid p := by
  intro ρ bound facts
  change (change r g.claim).holds p ρ
  simp only [Term.holds,meaning]
  apply ok
  · exact fun _ mem => carrier checks bound mem
  · intro h mem
    have valid := facts _ (List.mem_map_of_mem (f := change r) mem)
    simpa only [Term.holds,meaning] using valid

#print axioms meaning
#print axioms carrier
#print axioms renamed
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
