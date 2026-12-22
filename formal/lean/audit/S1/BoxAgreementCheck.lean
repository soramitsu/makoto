import BoxAgreementEffects

/-! Compute a mask from the initial owners and every possible
installation. Check all arms, including those never taken. -/
namespace Makoto.S1.Linear.Agreement
open Bridge OpenBoxes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000


def destinations : Plan → Live
  | .atom (.move _ i) | .atom (.send _ (some i)) => [i]
  | .seq a b | .either a b => destinations a ++ destinations b
  | .loop a => destinations a
  | _ => []

def mask (r : Routine) := r.start ++ destinations r.plan

def validate (bs : Live) (c : Mutable.Cmd) (a : Plan) : Bool :=
  match c,a with
  | .skip,.atom u => passive u
  | .atom step,.atom u => effect bs step u
  | .ret _ none,.finish => true
  | .ret _ (some _),.seq (.atom u) .finish => passive u
  | .brk _ d,.brk j | .cont _ d,.cont j => d == j
  | .seq c d,.seq a b | .branch _ _ c d,.either a b => validate bs c a && validate bs d b
  | .loop _ h _ _ _ d,.loop (.seq a (.either b (.brk 0))) => validate bs h a && validate bs d b
  | _,_ => false
termination_by structural c

def item : Item → Bool
  | .routine r => validate (mask r) r.fn.body r.plan
  | _ => true

theorem checkedEffect (id : Nat) (bs : Live) {step : Mutable.Step} {u : Action}
    (ok : effect bs step u = true) :
    Protect bs (fun _ => True) (Mutable.code id step) (.atom u) := by
  cases step with
  | put spot i x =>
    refine .gate (.act ?_)
    intro s t l r write owner old
    change Except.ok (Bridge.set s i (Bridge.read s x)) = (Except.ok t : Except Fault State) at write
    cases write
    exact copiedWord ok old owner
  | cmp spot i op x y | binary spot i op x y =>
    refine .gate (.act ?_)
    intro s t l r write owner old
    change Except.ok (Bridge.set s i (compute op (Bridge.read s x) (Bridge.read s y))) =
      (Except.ok t : Except Fault State) at write
    cases write
    simp [effect] at ok
    exact (inert old ok.2 owner).write ok.1 _
  | check => exact .check ok
  | call => exact .gate (.call (fun _ _ _ _ _ ready owner old => returned ok ready old owner))

theorem protectedBody (id : Nat) (f : Mutable.Fn) {bs : Live} {c : Mutable.Cmd} {a : Plan}
    (ok : validate bs c a = true) :
    Protect bs (fun _ => True) (Mutable.execute id f c) a := by
  induction c generalizing a with
  | skip => cases a <;> first | exact .skip ok | contradiction
  | atom s => cases a <;> first | exact checkedEffect id bs ok | contradiction
  | ret _ r =>
    cases r <;> cases a <;> first | exact .ret | contradiction | skip
    rename_i v left right
    cases left <;> cases right <;> first | exact .gate (.give ok) | contradiction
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

#print axioms checkedEffect
#print axioms protectedBody
end Makoto.S1.Linear.Agreement
