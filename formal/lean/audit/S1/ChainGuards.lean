import ChainChecks

/-! Interpret the entry, cut, recursive call and exit rows for three
independently sized roots. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {ρ : Env} {q : Shape} {l v d a j : Nat} {flag : Bool} {vs : Vars} {hs : Facts}

def Input (ρ : Env) (q : Shape) :=
  Array q.n (ρ.lists 0) ∧ Array q.m (ρ.lists 1) ∧ Array q.r (ρ.lists 2) ∧
    Word 64 (ρ.ints 3) ∧ Word 8 (ρ.ints 4)

def Init (ρ : Env) (q : Shape) (l : Nat) :=
  (Input ρ q ∧ ρ.ints 3 ≤ ↑l) ∧ ρ.ints 5 = ρ.ints 3 ∧ Word 64 (ρ.ints 5)

def Cut (ρ : Env) (q : Shape) (l v : Nat) (flag : Bool) :=
  Init ρ q l ∧ Array q.n (ρ.lists 6) ∧ Array q.m (ρ.lists 7) ∧ Array q.r (ρ.lists 8) ∧
    Word 64 (ρ.ints 9) ∧ ρ.ints 9 ≤ ↑v ∧ ρ.flags 10 = decide (ρ.ints 9 > 0) ∧ ρ.flags 10 = flag

def LoopBody (ρ : Env) (q : Shape) (l v d : Nat) :=
  (Cut ρ q l v true ∧ ρ.ints 11 = ρ.ints 9 - d ∧ Word 64 (ρ.ints 11)) ∧
    ρ.ints 12 = ρ.ints 11 ∧ Word 64 (ρ.ints 12)

def RecTest (ρ : Env) (q : Shape) (l : Nat) :=
  ((Input ρ q ∧ ρ.ints 3 ≤ ↑l) ∧ ρ.flags 5 = decide (ρ.ints 3 > 0)) ∧ ρ.flags 5 = true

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

theorem recur_iff : Holds ρ (recTest q l ++ asNum 6 (dec 3 d)) ↔
    RecTest ρ q l ∧ ρ.ints 6 = ρ.ints 3 - d ∧ Word 64 (ρ.ints 6) := by
  simp only [holds_append,rec_iff,Cross.asNum_iff,dec,E.eval]

theorem branch_iff : Holds ρ (branchStart q l ++ [test 5 true]) ↔
    (Input ρ q ∧ ρ.flags 5 = decide (ρ.ints 3 < ↑l)) ∧ ρ.flags 5 = true := by
  simp only [branchStart,holds_append,inputs_iff,Cross.holds_one,test,E.eval]
  rfl


theorem lengths_iff {rs : Nat → Nat} {n m r : Nat} :
    Lengths ρ (triple n m r) rs ↔
    (ρ.lists (rs 0)).length = n ∧ (ρ.lists (rs 1)).length = m ∧ (ρ.lists (rs 2)).length = r := by
  constructor
  · exact fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
  · rintro ⟨x,y,z⟩ i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact x
    · exact y
    · exact z

theorem posts_iff : Valid (posts q vs hs j a) ↔
    ∀ ρ, Holds ρ hs → Lengths ρ (triple q.sizeP q.sizeQ q.sizeR) (fun i => a+i) := by
  simp only [posts,valid_cons,valid_nil,and_true,Row.valid,row,Cross.length_iff,lengths_iff]
  exact ⟨fun h τ t => ⟨h.1 τ t,h.2.1 τ t,h.2.2 τ t⟩,
    fun h => ⟨fun τ t => (h τ t).1,fun τ t => (h τ t).2.1,fun τ t => (h τ t).2.2⟩⟩

theorem Input.lengths (h : Input ρ q) : Lengths ρ q.sizes id :=
  lengths_iff.mpr ⟨h.1.1,h.2.1.1,h.2.2.1.1⟩

theorem resumed_lengths {rs : Nat → Nat} {u : Nat} (h : Holds ρ (resumed q rs u)) :
    Lengths ρ q.sizes (fun i => u+3+i) := by
  simp only [resumed,holds_cons,holds_nil,and_true,Cross.array_ok] at h
  obtain ⟨p,_,t,_,r,_,_,_,_,x,y,z⟩ := h
  apply lengths_iff.mpr
  rw [show ρ.lists (u+3) = ρ.lists u from x,show ρ.lists (u+4) = ρ.lists (u+1) from y,
    show ρ.lists (u+5) = ρ.lists (u+2) from z]
  exact ⟨p.1,t.1,r.1⟩

theorem joined_iff {rs : Nat → Nat} : Holds ρ (joined rs a hs) ↔
    if ρ.flags 5 then Holds ρ hs ∧ ρ.lists a = ρ.lists (rs 0) ∧
      ρ.lists (a+1) = ρ.lists (rs 1) ∧ ρ.lists (a+2) = ρ.lists (rs 2)
    else ρ.lists a = ρ.lists 0 ∧ ρ.lists (a+1) = ρ.lists 1 ∧ ρ.lists (a+2) = ρ.lists 2 := by
  simp only [joined,holds_append,edges_iff,choose_iff,test,E.eval]
  cases ρ.flags 5 <;> simp [and_assoc]

theorem joined_lengths {rs sizes : Nat → Nat} (pre : Lengths ρ sizes id)
    (good : Holds ρ hs → Lengths ρ sizes rs) (arms : Holds ρ (joined rs a hs)) :
    Lengths ρ sizes (fun i => a+i) := by
  rw [joined_iff] at arms
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  split at arms
  · obtain ⟨h,x,y,z⟩ := arms
    specialize good h i hi
    rcases this with rfl|rfl|rfl <;> simp only [Nat.add_zero,x,y,z] <;> exact good
  · obtain ⟨x,y,z⟩ := arms
    specialize pre i hi
    rcases this with rfl|rfl|rfl <;> simp only [Nat.add_zero,x,y,z] <;> exact pre

end Makoto.S1.Chain
