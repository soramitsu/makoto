import DynamicAccess

/-! Interpret each prefix of the generated inventory. Earlier arithmetic
facts use the cut versions for a loop and the entry arguments for a
recursive call. The checks after each loan include its exact writeback. -/
namespace Makoto.S1.Dynamic
open Projection
set_option maxHeartbeats 2400000

variable {n l v d : Nat} {ρ : Env} {m : Mode}

def Input (n : Nat) (ρ : Env) := Array n (ρ.lists 0) ∧ Word 64 (ρ.ints 1)
def Entry (n l : Nat) (ρ : Env) := Input n ρ ∧ ρ.ints 1 ≤ ↑l
def Init (n l : Nat) (ρ : Env) :=
  Entry n l ρ ∧ ρ.ints 2 = ρ.ints 1 ∧ Word 64 (ρ.ints 2)
def Cut (n l v : Nat) (ρ : Env) :=
  Init n l ρ ∧ Array n (ρ.lists 3) ∧ Word 64 (ρ.ints 4) ∧ ρ.ints 4 ≤ ↑v ∧
    ρ.flags 5 = true ∧ 0 < ρ.ints 4
def Body (n l v d : Nat) (ρ : Env) :=
  Cut n l v ρ ∧ ρ.ints 6 = ρ.ints 4 - ↑d ∧ Word 64 (ρ.ints 6) ∧
    ρ.ints 7 = ρ.ints 6 ∧ Word 64 (ρ.ints 7)
def Test (n l : Nat) (ρ : Env) :=
  Entry n l ρ ∧ ρ.flags 2 = true ∧ 0 < ρ.ints 1
def Call (n l d : Nat) (ρ : Env) :=
  Test n l ρ ∧ ρ.ints 3 = ρ.ints 1 - ↑d ∧ Word 64 (ρ.ints 3)

theorem input_iff : Holds ρ (input n) ↔ Input n ρ := by
  simp only [input,holds_cons,holds_nil,array_iff,word_iff,E.eval,and_true]
  rfl

theorem entry_iff : Holds ρ (entry n l) ↔ Entry n l ρ := by
  simp only [entry,holds_append,input_iff,holds_cons,holds_nil,and_true,E.eval]
  rfl

theorem init_iff : Holds ρ (init n l) ↔ Init n l ρ := by
  simp only [init,holds_append,entry_iff,holds_cons,holds_nil,and_true,word_iff,E.eval]
  rfl

theorem root_iff : Holds ρ (branch n l).facts ↔
    Input n ρ ∧ ρ.flags 2 = true ∧ ρ.ints 1 < ↑l := by
  simp only [branch,holds_append,input_iff,holds_cons,holds_nil,and_true,E.eval]
  cases h : ρ.flags 2 <;> simp

private theorem array_cut :
    (E.and (.eq (.len (.bv 3)) (.num n)) (elements (.bv 3) (.num n))).eval ρ 0 ↔
      Array n (ρ.lists 3) := by
  have eq : (E.eq (.len (.bv 3)) (.num n)).eval ρ 0 ↔ (ρ.lists 3).length = n :=
    Int.ofNat_inj
  rw [E.eval,eq]
  exact and_congr_right fun len => elements_iff _ _ _
    (by simp [E.eval,Makoto.Seq.len,len]) (fun _ => rfl) (fun _ => rfl)

theorem cut_iff : Holds ρ (cut n l v) ↔ Cut n l v ρ := by
  simp only [cut,Cut,holds_append,init_iff,holds_cons,holds_nil,and_true,array_cut,word_iff]
  simp only [E.eval]
  cases h : ρ.flags 5 <;> simp

theorem loop_iff : Holds ρ (loop n l v d).facts ↔ Body n l v d ρ := by
  simp only [loop,holds_append,cut_iff,holds_cons,holds_nil,and_true,word_iff,diff,E.eval]
  rfl

theorem test_iff : Holds ρ (test n l) ↔ Test n l ρ := by
  simp only [test,Test,holds_append,entry_iff,holds_cons,holds_nil,and_true,E.eval]
  cases h : ρ.flags 2 <;> simp

theorem recur_iff : Holds ρ (recur n l d).facts ↔ Call n l d ρ := by
  simp only [recur,holds_append,test_iff,holds_cons,holds_nil,and_true,word_iff,diff,E.eval]
  rfl

def LoopChecks (m : Mode) (n l v d : Nat) :=
  let s := loop n l v d
  (∀ ρ, Init n l ρ → ρ.ints 2 ≤ ↑v) ∧
  (∀ ρ, Body n l v d ρ ∧ Holds ρ (s.write m) → ρ.ints 7 ≤ ↑v) ∧
  (∀ ρ, Body n l v d ρ ∧ Holds ρ (s.write m) ∧ ρ.ints 7 ≤ ↑v →
    0 ≤ ρ.ints 4 ∧ ρ.ints 7 < ρ.ints 4) ∧
  (∀ ρ, Cut n l v ρ → Word 64 (ρ.ints 4 - ↑d)) ∧ Valid (s.bounds m)

def RecChecks (m : Mode) (n l d : Nat) :=
  let s := recur n l d
  (∀ ρ, Test n l ρ → Word 64 (ρ.ints 1 - ↑d)) ∧ Valid (s.bounds m) ∧
  (∀ ρ, Call n l d ρ ∧ Holds ρ (s.write m) → ρ.ints 3 ≤ ↑l) ∧
  (∀ ρ, Call n l d ρ ∧ Holds ρ (s.write m) → 0 ≤ ρ.ints 1 ∧ ρ.ints 3 < ρ.ints 1)

theorem loop_checks : Valid (caller n m (.loop l v d)) ↔ LoopChecks m n l v d := by
  simp only [caller,valid_append,valid_cons,valid_nil,Row.valid,row,holds_append,init_iff,
    loop_iff,cut_iff,word_iff,holds_cons,holds_nil,diff,dropRank,E.eval,and_true,and_assoc]
  rfl

theorem rec_checks : Valid (caller n m (.recur l d)) ↔ RecChecks m n l d := by
  simp only [caller,valid_append,valid_cons,valid_nil,Row.valid,row,holds_append,test_iff,
    recur_iff,word_iff,diff,dropRank,E.eval,and_true,and_assoc]
  rfl

end Makoto.S1.Dynamic
