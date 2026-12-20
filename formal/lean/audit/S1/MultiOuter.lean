import MultiFacts

/-! Interpret the entry, cut, recursive call and exit rows for two
independently sized roots. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {ρ : Env} {q : Shape} {l v d a j : Nat} {flag : Bool} {vs : Vars} {hs : Facts}

def Input (ρ : Env) (q : Shape) :=
  Array q.n (ρ.lists 0) ∧ Array q.m (ρ.lists 1) ∧ Word 64 (ρ.ints 2) ∧ Word 8 (ρ.ints 3)

def Init (ρ : Env) (q : Shape) (l : Nat) :=
  (Input ρ q ∧ ρ.ints 2 ≤ ↑l) ∧ ρ.ints 4 = ρ.ints 2 ∧ Word 64 (ρ.ints 4)

def Cut (ρ : Env) (q : Shape) (l v : Nat) (flag : Bool) :=
  Init ρ q l ∧ Array q.n (ρ.lists 5) ∧ Array q.m (ρ.lists 6) ∧
    Word 64 (ρ.ints 7) ∧ ρ.ints 7 ≤ ↑v ∧ ρ.flags 8 = decide (ρ.ints 7 > 0) ∧ ρ.flags 8 = flag

def LoopBody (ρ : Env) (q : Shape) (l v d : Nat) :=
  (Cut ρ q l v true ∧ ρ.ints 9 = ρ.ints 7 - d ∧ Word 64 (ρ.ints 9)) ∧
    ρ.ints 10 = ρ.ints 9 ∧ Word 64 (ρ.ints 10)

def RecTest (ρ : Env) (q : Shape) (l : Nat) :=
  ((Input ρ q ∧ ρ.ints 2 ≤ ↑l) ∧ ρ.flags 4 = decide (ρ.ints 2 > 0)) ∧ ρ.flags 4 = true

theorem inputs_iff : Holds ρ (inputs q) ↔ Input ρ q := by
  simp only [inputs,Input,holds_cons,holds_nil,and_true,Cross.array_ok,word_iff,E.eval]

theorem init_iff : Holds ρ (setup q l) ↔ Init ρ q l := by
  simp only [setup,entry,Init,holds_append,inputs_iff,Cross.holds_one,Cross.asNum_iff,less,E.eval]

theorem cut_iff : Holds ρ (cut q l v flag) ↔ Cut ρ q l v flag := by
  simp only [cut,Cut,holds_append,init_iff,holds_cons,holds_nil,and_true,Cross.array_ok,word_iff,
    less,test,E.eval]
  rfl

theorem loop_iff : Holds ρ (body q l v d) ↔ LoopBody ρ q l v d := by
  simp only [body,LoopBody,holds_append,cut_iff,Cross.asNum_iff,dec,E.eval]

theorem rec_iff : Holds ρ (recTest q l) ↔ RecTest ρ q l := by
  simp only [recTest,recStart,entry,RecTest,holds_append,inputs_iff,Cross.holds_one,less,test,E.eval]
  rfl

theorem recur_iff : Holds ρ (recTest q l ++ asNum 5 (dec 2 d)) ↔
    RecTest ρ q l ∧ ρ.ints 5 = ρ.ints 2 - d ∧ Word 64 (ρ.ints 5) := by
  simp only [holds_append,rec_iff,Cross.asNum_iff,dec,E.eval]

theorem branch_iff : Holds ρ (branchStart q l ++ [test 4 true]) ↔
    (Input ρ q ∧ ρ.flags 4 = decide (ρ.ints 2 < ↑l)) ∧ ρ.flags 4 = true := by
  simp only [branchStart,guardFact,holds_append,inputs_iff,Cross.holds_one,test,E.eval]
  rfl

theorem posts_iff : Valid (posts q vs hs j a) ↔
    ∀ ρ, Holds ρ hs → Lengths ρ q.sizeP q.sizeQ a := by
  simp only [posts,valid_cons,valid_nil,and_true,Row.valid,row,Cross.length_iff,Lengths]
  exact ⟨fun h τ t => ⟨h.1 τ t,h.2 τ t⟩,fun h => ⟨fun τ t => (h τ t).1,fun τ t => (h τ t).2⟩⟩

theorem Input.lengths (h : Input ρ q) : Lengths ρ q.n q.m 0 := ⟨h.1.1,h.2.1.1⟩

theorem resumed_lengths {r u : Nat} (h : Holds ρ (resumed q r u)) :
    Lengths ρ q.n q.m (u+2) := by
  simp only [resumed,holds_cons,holds_nil,and_true,Cross.array_ok] at h
  obtain ⟨p,_,t,_,_,_,x,y⟩ := h
  unfold Lengths
  rw [show ρ.lists (u+2) = ρ.lists u from x,show ρ.lists (u+2+1) = ρ.lists (u+1) from y]
  exact ⟨p.1,t.1⟩

end Makoto.S1.Multi
