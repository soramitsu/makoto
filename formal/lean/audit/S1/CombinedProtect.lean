import CombinedCall

/-! Protection is relative to a reachable prefix. In a loop the
    invariant records an arbitrary finite sequence of completed rounds.
    This permits actual callee postconditions to justify writeback. -/
namespace Makoto.S1.Linear.Combined
open Bridge OpenBoxes
open Agreement (Agree passive mask)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

inductive Protect (ds : Linear.Table) (mask : Live) : (State → Prop) → Body → Plan → Prop where
  | skip {q a} : passive a = true → Protect ds mask q .skip (.atom a)
  | act {q o a} : (∀ s t l r, Op.run o s (.ok t) → applyAction l 0 a = some r →
      Agree mask s l → Agree mask t r) → Protect ds mask q (.act o) (.atom a)
  | check {q f a} : passive a = true → Protect ds mask q (.check f) (.atom a)
  | ret {q v} : Protect ds mask q (.ret v) .finish
  | give {q v a} : passive a = true → Protect ds mask q (.ret v) (.seq (.atom a) .finish)
  | brk {q d} : Protect ds mask q (.brk d) (.brk d)
  | cont {q d} : Protect ds mask q (.cont d) (.cont d)

  | call {q : State → Prop} {id enter resume a} :
      (∀ s t v g l r, q s → Run (program ds) ((program ds).lookup id).body (enter s) t (.ret v) g →
        applyAction l v a = some r → Agree mask s l →
        ∃ child, Boundary ds mask id enter resume a s t v l r child) →
      Protect ds mask q (.call id enter resume) (.atom a)
  | gate {q test e c a} : Protect ds mask (fun s => q s ∧ test s = true) c a →
      Protect ds mask q (.branch test c (.abort e)) a
  | seq {q c d a b} : Protect ds mask q c a →
      Protect ds mask (fun t => ∃ s g, q s ∧ Run (program ds) c s t .next g) d b →
      Protect ds mask q (.seq c d) (.seq a b)
  | either {q test c d a b} : Protect ds mask (fun s => q s ∧ test s = true) c a →
      Protect ds mask (fun s => q s ∧ test s = false) d b →
      Protect ds mask q (.branch test c d) (.either a b)
  | loop {q steady : State → Prop} {inv ord c a} :
      (∀ s, q s → steady s) →
      (∀ s t x g, steady s → Run (program ds) c s t x g → back x = true → steady t) →
      Protect ds mask steady c a → Protect ds mask q (.loop inv ord c) (.loop a)

open Mutable
variable {ds : Linear.Table} {id : Nat} {caller : Routine} {old : State}
    {q : State → Prop}

def Located (ds : Linear.Table) (id : Nat) (caller : Routine) (old : State)
    (q : State → Prop) (cmd : Cmd) :=
  ∀ s, q s → ∀ c t, OpenLoans.WithinBody (ds.map erase) id caller.fn c t cmd s →
    OpenLoans.At (ds.map erase) id caller.fn old c t

def Calls (ds : Linear.Table) (id : Nat) (caller : Routine) (old : State) :=
  ∀ c s, OpenLoans.At (ds.map erase) id caller.fn old c s →
    ∃ g, OpenLoans.Transfer (ds.map erase) id caller.fn old c s g

theorem checkedEffect (atFn : ds[id]? = some (.routine caller)) (adm : pre caller.fn.base old)
    (calls : Calls ds id caller old) {step : Step} {u : Action}
    (here : Located ds id caller old q (.atom step)) (ok : effect ds (mask caller) step u = true) :
    Protect ds (mask caller) q (Mutable.code id step) (.atom u) := by
  cases step with
  | put spot i x =>
    refine .gate (.act ?_)
    intro s t l r write owner old
    change Except.ok (Bridge.set s i (Bridge.read s x)) = (Except.ok t : Except Fault State) at write
    cases write
    exact Agreement.copiedWord ok old owner
  | cmp spot i op x y | binary spot i op x y =>
    refine .gate (.act ?_)
    intro s t l r write owner old
    change Except.ok (Bridge.set s i (compute op (Bridge.read s x) (Bridge.read s y))) =
      (Except.ok t : Except Fault State) at write
    cases write
    simp [effect,Agreement.effect] at ok
    exact (Agreement.inert old ok.2 owner).write ok.1 _
  | check => exact .check ok

  | call spot d j args =>
    refine .gate (.call ?_)
    intro s t v g l r hit child sent agree
    have path := here s hit.1 ⟨spot,d,j,args⟩ s .here
    obtain ⟨_,transfer⟩ := calls _ _ path
    exact boundary atFn adm path transfer ok child sent agree

theorem protectedBody (atFn : ds[id]? = some (.routine caller)) (adm : pre caller.fn.base old)
    (calls : Calls ds id caller old) {c : Cmd} {a : Plan}
    (here : Located ds id caller old q c) (ok : validate ds (mask caller) c a = true) :
    Protect ds (mask caller) q (Mutable.execute id caller.fn c) a := by
  induction c generalizing a q with
  | skip => cases a <;> first | exact .skip ok | contradiction
  | atom s => cases a <;> first | exact checkedEffect atFn adm calls here ok | contradiction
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
    refine .seq (ih ?_ l) (jh ?_ r)
    · exact fun s hs _ _ edge => here s hs _ _ (.under .first edge)
    · rintro _ ⟨s,g,hs,first⟩ _ _ edge
      exact here s hs _ _ (.under (.second ⟨g,first⟩) edge)
  | branch _ _ _ _ ih jh =>
    cases a <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    refine .gate (.either (ih ?_ l) (jh ?_ r))
    · exact fun s hs _ _ edge =>
        here s hs.1.1 _ _ (.under (.yes (of_decide_eq_true hs.2)) edge)
    · exact fun s hs _ _ edge =>
        here s hs.1.1 _ _ (.under (.no (of_decide_eq_false hs.2)) edge)
  | loop site h test qs rank b ih jh =>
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

    let steady := fun t => ∃ s, q s ∧ OpenLoans.Rounds (ds.map erase) id caller.fn site h test b s t
    refine .loop (steady := steady) (fun s hs => ⟨s,hs,.start⟩) ?_
      (.seq (ih ?_ l) (.gate (.either (jh ?_ r) .brk)))
    · rintro _ _ _ _ ⟨s,hs,rounds⟩ ran again
      exact ⟨s,hs,.snoc rounds ran again⟩
    · rintro _ ⟨s,hs,rounds⟩ _ _ edge
      exact here s hs _ _ (.under (.head rounds) edge)
    · rintro _ ⟨⟨⟨_,g,⟨s,hs,rounds⟩,headRun⟩,_⟩,test⟩ _ _ edge
      exact here s hs _ _ (.under (.body rounds ⟨g,headRun⟩ (of_decide_eq_true test)) edge)

#print axioms checkedEffect
#print axioms protectedBody
end Makoto.S1.Linear.Combined
