import LinearRelease

/-! Check the control pairing between the erased word program and the
decoded linear actions. Use the actual S1 Code, including the guards
and the loop-head test inserted by the word semantics. -/
namespace Makoto.S1.Linear.OpenBoxes
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

abbrev Body := Code State Int

inductive Shape : Body → Plan → Prop where
  | skip {a} : Shape .skip (.atom a)
  | act {o a} : Shape (.act o) (.atom a)
  | check {q a} : Shape (.check q) (.atom a)
  | ret {v} : Shape (.ret v) .finish
  | give {v a} : Shape (.ret v) (.seq (.atom a) .finish)
  | brk {d} : Shape (.brk d) (.brk d)
  | cont {d} : Shape (.cont d) (.cont d)
  | call {id enter resume a} : Shape (.call id enter resume) (.atom a)
  | gate {test e c a} : Shape c a → Shape (.branch test c (.abort e)) a
  | seq {c d a b} : Shape c a → Shape d b → Shape (.seq c d) (.seq a b)
  | either {test c d a b} : Shape c a → Shape d b → Shape (.branch test c d) (.either a b)
  | loop {inv ord c a} : Shape c a → Shape (.loop inv ord c) (.loop a)

def align (c : Mutable.Cmd) (a : Plan) : Bool :=
  match c,a with
  | .skip,.atom _ | .atom _,.atom _ | .ret _ none,.finish
  | .ret _ (some _),.seq (.atom _) .finish => true
  | .brk _ d,.brk j | .cont _ d,.cont j => d == j
  | .seq c d,.seq a b | .branch _ _ c d,.either a b => align c a && align d b
  | .loop _ h _ _ _ d,.loop (.seq a (.either b (.brk 0))) => align h a && align d b
  | _,_ => false
termination_by structural c

theorem aligned (id : Nat) (f : Mutable.Fn) {c : Mutable.Cmd} {a : Plan}
    (ok : align c a = true) : Shape (Mutable.execute id f c) a := by
  induction c generalizing a with
  | skip => cases a <;> first | exact .skip | contradiction
  | atom s =>
    cases a <;> try contradiction
    cases s with
    | put | binary | cmp => exact .gate .act
    | check => exact .check
    | call => exact .gate .call
  | ret _ r =>
    cases r <;> cases a <;> first | exact .ret | contradiction | skip
    rename_i v left right
    cases left <;> cases right <;> first | exact .gate .give | contradiction
  | brk _ d =>
    cases a <;> try contradiction
    cases eq_of_beq ok
    exact .brk
  | cont _ d =>
    cases a <;> try contradiction
    cases eq_of_beq ok
    exact .cont
  | seq _ _ ih jh =>
    cases a <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact .seq (ih l) (jh r)
  | branch _ _ _ _ ih jh =>
    cases a <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact .gate (.either (ih l) (jh r))
  | loop _ _ _ _ _ _ ih jh =>
    cases a <;> try contradiction
    rename_i round
    cases round <;> try contradiction
    rename_i head choice
    cases choice <;> try contradiction
    rename_i body stop
    cases stop <;> try contradiction
    rename_i d
    cases d <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact .loop (.seq (ih l) (.gate (.either (jh r) .brk)))

def eligible : Item → Bool
  | .routine r => r.start.all (· < r.fn.base.arity) && align r.fn.body r.plan
  | _ => true

theorem admitted {ds : Linear.Table} {i : Nat} {r : Routine} {s : State}
    (ok : ds.all eligible = true) (found : ds[i]? = some (.routine r))
    (initially : pre r.fn.base s) :
    Shape (Mutable.block i r.fn) r.plan ∧ Ready r.start s ∧ Owns r.start (project r.start s) := by
  have pass := List.all_eq_true.mp ok _ (List.mem_of_getElem? found)
  simp only [eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  have ready : Ready r.start s := by
    obtain ⟨xs,rfl,len,_⟩ := initially
    intro j live
    have bound : j < xs.length := by rw [len]; exact pass.1 j live
    exact ⟨_,List.getElem?_eq_getElem bound⟩
  exact ⟨aligned i r.fn pass.2,ready,project_owns ready⟩

#print axioms aligned
#print axioms admitted
end Makoto.S1.Linear.OpenBoxes
