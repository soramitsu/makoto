import DataRankedDigitRead

/-! Some equations determine their own answers even at a negative
    counter. Establish these before ranking their callers. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Foundation where
  known : Nat → Bool
  answers : Meaning

def Foundation.Valid (p : Program) (s : Foundation) : Prop :=
  ∀ M, Same M s.answers s.known ↔ Extend.Holds p s.known M

namespace Digits

def code (p : Program) (i : Nat) : Option Code := p.specFns[i]?.bind (read i)

noncomputable def values (p : Program) (i : Nat) : Answer :=
  match code p i with
  | some c => value c
  | none => fun _ => .unit

noncomputable def foundation (p : Program) : Foundation :=
  ⟨fun i => (code p i).isSome,⟨values p,fun i xs => (values p i xs).yes⟩⟩

theorem valid (p : Program) : Foundation.Valid p (foundation p) := by
  intro M
  constructor
  · intro same i f xs hit take
    have present : (code p i).isSome := take
    obtain ⟨c,readCode⟩ := Option.isSome_iff_exists.mp present
    have readFn : read i f = some c := by simpa [code,hit] using readCode
    obtain ⟨eq,truth⟩ := same i take
    change @Meaning.value M i = values p i at eq
    change @Meaning.truth M i = fun ys => (values p i ys).yes at truth
    rw [(equation (M := M) (p := p) readFn xs).2,eq,truth]
    simp only [values,readCode]
    exact ⟨solves c xs,iff_of_eq (congrArg Image.yes (solves c xs))⟩
  · intro valid i take
    obtain ⟨c,readCode⟩ := Option.isSome_iff_exists.mp (show (code p i).isSome from take)
    obtain ⟨f,hit,readFn⟩ := Option.bind_eq_some_iff.mp readCode
    have law := fun xs => valid i f xs hit take
    have shape := fun xs => equation (M := M) (p := p) readFn xs
    have eq : @Meaning.value M i = values p i := by
      simp only [values,readCode]
      exact unique (shape []).1 (fun xs => (law xs).1.trans (shape xs).2)
    refine ⟨eq,?_⟩
    change @Meaning.truth M i = fun ys => (values p i ys).yes
    funext xs
    rw [← eq,(law xs).1]
    exact propext (law xs).2

#print axioms valid
end Digits
end Makoto.S1.Raw.Full.Goal.Ranked
