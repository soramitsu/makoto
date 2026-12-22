import SignedScaleGoals

/-! Read each category of generated rows as conditions at one
point of the loop. Clauses that are proved sequentially may rely
on all earlier clauses, but must still imply their conjunction. -/
namespace Makoto.S1.SignedScale
open Bridge (Env Term Goal Carrier Holds Valid Inventory Fits)

variable {hs cs : List Term} {ρ : Env} {vs : Vars} {i : Nat} {q : Shape}

theorem append : Holds (hs ++ cs) ρ ↔ Holds hs ρ ∧ Holds cs ρ := by
  simp [Holds,List.mem_append,or_imp,forall_and]

theorem cons {t : Term} : Holds (t::hs) ρ ↔ t.holds ρ ∧ Holds hs ρ := by
  simp [Holds]

theorem one {t : Term} : Holds [t] ρ ↔ t.holds ρ := by simp [Holds]

theorem checks_iff {site : Nat} {kind : String} {learn : Bool} :
    Valid (checks site kind vs learn hs i cs) ↔ Checks vs hs cs := by
  induction cs generalizing hs i with
  | nil => simp [checks,Valid,Checks,Holds]
  | cons c cs ih =>
    rw [checks,show ∀ (g : Goal) gs, Valid (g::gs) ↔ g.valid ∧ Valid gs from
      fun _ _ => by simp [Valid],ih]
    constructor
    · rintro ⟨head,tail⟩ ρ fits pre
      have row := head ρ fits pre
      refine cons.mpr ⟨row,tail ρ fits ?_⟩
      split
      · exact append.mpr ⟨pre,one.mpr row⟩
      exact pre
    intro all
    refine ⟨fun τ ok pre => (cons.mp (all τ ok pre)).1,?_⟩
    intro τ ok held
    apply (cons.mp (all τ ok ?_)).2
    split at held
    · exact (append.mp held).1
    exact held

theorem valid_append {a b : List Goal} : Valid (a ++ b) ↔ Valid a ∧ Valid b := by
  simp [Valid,List.mem_append,or_imp,forall_and]

structure Conditions (q : Shape) : Prop where
  start : Checks entryVars q.entry (q.inv 3 4)
  preserve : Checks stepVars q.body (q.inv 12 10)
  decrease : Checks stepVars (q.body ++ q.inv 12 10) [rank]
  mul : Checks loopVars (q.cut true) [word product]
  add : Checks mulVars q.scaled [word sum]
  sub : Checks addVars q.added [word dec]
  post : Checks loopVars (q.cut false) q.exit

theorem conditions : Valid q.goals ↔ Conditions q := by
  simp only [Shape.goals,valid_append,checks_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  rintro ⟨a,b,c,d,e,f,g⟩
  exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩

theorem word_iff {x : Term} : (word x).holds ρ ↔ Word (x.val ρ) := by
  simp [word,Term.holds,Term.val,Word]

theorem bind_iff {x : Term} : Holds (bindInt i x) ρ ↔ ρ i = x.val ρ ∧ Word (ρ i) := by
  rw [bindInt,cons,one,word_iff]
  simp [Term.holds,Term.val]

theorem inv_iff {j : Nat} : Holds (q.inv i j) ρ ↔ q.Inv (ρ i) (ρ j) := by
  simp [Shape.inv,Holds,Term.holds,Term.val,Shape.Inv]

theorem exit_iff : Holds q.exit ρ ↔ q.Post (ρ 6) := by
  simp [Shape.exit,Holds,Term.holds,Term.val,Shape.Post]

theorem entry_iff : Holds q.entry ρ ↔
    Word (ρ 0) ∧ Word (ρ 1) ∧ Word (ρ 2) ∧ q.Input (ρ 0) (ρ 1) (ρ 2) ∧
      (ρ 3 = ρ 0 ∧ Word (ρ 3)) ∧ ρ 4 = ρ 2 ∧ Word (ρ 4) := by
  simp only [Shape.entry,append,bind_iff,cons,word_iff]
  simp [Holds,Term.holds,Term.val,Shape.Input,Shape.Factor,and_assoc]

theorem cut_iff {b : Bool} : Holds (q.cut b) ρ ↔
    Holds q.entry ρ ∧ Word (ρ 5) ∧ Word (ρ 6) ∧ q.Inv (ρ 5) (ρ 6) ∧
      ρ 7 = (if 0 < ρ 5 then 1 else 0) ∧ ρ 7 = (if b then 1 else 0) := by
  rw [Shape.cut,append,append,append,cons,one,word_iff,word_iff,inv_iff,cons,one]
  simp [Term.holds,Term.val,and_assoc]

theorem scaled_iff : Holds q.scaled ρ ↔
    Holds (q.cut true) ρ ∧ ρ 8 = ρ 5 * ρ 1 ∧ Word (ρ 8) := by
  rw [Shape.scaled,append,bind_iff]; rfl

theorem added_iff : Holds q.added ρ ↔
    Holds q.scaled ρ ∧ (ρ 9 = ρ 8 + ρ 6 ∧ Word (ρ 9)) ∧ ρ 10 = ρ 9 ∧ Word (ρ 10) := by
  rw [Shape.added,append,append,bind_iff,bind_iff,and_assoc]; rfl

theorem body_iff : Holds q.body ρ ↔
    Holds q.added ρ ∧ (ρ 11 = ρ 5 - 1 ∧ Word (ρ 11)) ∧ ρ 12 = ρ 11 ∧ Word (ρ 12) := by
  rw [Shape.body,append,append,bind_iff,bind_iff,and_assoc]; rfl

end Makoto.S1.SignedScale
