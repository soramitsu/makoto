import CrossGoals
import ArrayRows

/-! Explicit interpretations of the arithmetic and guard rows. An
unselected edge contributes only implications. A selected edge carries
its entire list of facts and the equation for the joined root. -/
namespace Makoto.S1.Cross
open Projection

variable {ρ : Env} {q : Shape} {b : Block} {x y : E .prop} {hs : Facts}
  {n i l v d dst new old : Nat} {flag : Bool}

theorem holds_one : Holds ρ [x] ↔ x.eval ρ 0 := by simp [holds_cons,holds_nil]

theorem length_iff : (lengthEq i n).eval ρ 0 ↔ (ρ.lists i).length = n := by
  change (↑(ρ.lists i).length : Int) = ↑n ↔ _
  exact Int.ofNat_inj

theorem array_ok : (array i n).eval ρ 0 ↔ Array n (ρ.lists i) := by
  rw [array,E.eval,length_iff]
  exact and_congr_right fun len => elements_iff _ _ _
    (by simp [E.eval,Makoto.Seq.len,len]) (fun _ => rfl) (fun _ => rfl)

theorem join_iff : Holds ρ (joinFacts x y hs dst new old) ↔
    (x.eval ρ 0 ∨ y.eval ρ 0) ∧
    (x.eval ρ 0 → Holds ρ hs ∧ ρ.lists dst = ρ.lists new) ∧
    (y.eval ρ 0 → ρ.lists dst = ρ.lists old) := by
  have h (zs : Facts) : Holds ρ (zs.map (E.imp x)) ↔ (x.eval ρ 0 → Holds ρ zs) := by
    constructor
    · exact fun done yes e mem => (show x.eval ρ 0 → e.eval ρ 0 from
        done _ (List.mem_map_of_mem mem)) yes
    · intro done e mem
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
      exact fun yes => done yes a m
  simp only [joinFacts,holds_append,h,holds_one,E.eval,and_assoc]

theorem asNum_iff {e : E .int} :
    Holds ρ (asNum i e) ↔ ρ.ints i = e.eval ρ 0 ∧ Word 64 (ρ.ints i) := by
  rw [asNum,holds_cons,holds_one,word_iff]
  rfl

def Input (ρ : Env) (n : Nat) :=
  Array n (ρ.lists 0) ∧ Word 64 (ρ.ints 1) ∧ Word 8 (ρ.ints 2)

def Init (ρ : Env) (n l : Nat) :=
  (Input ρ n ∧ ρ.ints 1 ≤ ↑l) ∧ ρ.ints 3 = ρ.ints 1 ∧ Word 64 (ρ.ints 3)

def Cut (ρ : Env) (n l v : Nat) (flag : Bool) :=
  Init ρ n l ∧ Array n (ρ.lists 4) ∧ Word 64 (ρ.ints 5) ∧ ρ.ints 5 ≤ ↑v ∧
    ρ.flags 6 = decide (ρ.ints 5 > 0) ∧ ρ.flags 6 = flag

def LoopBody (ρ : Env) (n l v d : Nat) :=
  (Cut ρ n l v true ∧ ρ.ints 7 = ρ.ints 5 - d ∧ Word 64 (ρ.ints 7)) ∧
   ρ.ints 8 = ρ.ints 7 ∧ Word 64 (ρ.ints 8)

def RecTest (ρ : Env) (n l : Nat) :=
  ((Input ρ n ∧ ρ.ints 1 ≤ ↑l) ∧ ρ.flags 3 = decide (ρ.ints 1 > 0)) ∧ ρ.flags 3 = true

theorem inputs_iff : Holds ρ (inputs n) ↔ Input ρ n := by
  simp only [inputs,Input,holds_cons,holds_nil,and_true,array_ok,word_iff,E.eval]

theorem init_iff : Holds ρ (setup n l) ↔ Init ρ n l := by
  simp only [setup,entry,Init,holds_append,inputs_iff,holds_one,asNum_iff,less,E.eval]

theorem cut_iff : Holds ρ (cut n l v flag) ↔ Cut ρ n l v flag := by
  simp only [cut,Cut,holds_append,init_iff,holds_cons,holds_nil,and_true,array_ok,word_iff,
    less,test,E.eval]
  rfl

theorem loop_iff : Holds ρ (loop n l v d).facts ↔ LoopBody ρ n l v d := by
  simp only [loop,LoopBody,holds_append,cut_iff,asNum_iff,dec,E.eval]

theorem rec_iff : Holds ρ (recTest n l) ↔ RecTest ρ n l := by
  simp only [recTest,recStart,entry,RecTest,holds_append,inputs_iff,holds_one,less,test,E.eval]
  rfl

theorem recur_iff : Holds ρ (recur n l d).facts ↔
    RecTest ρ n l ∧ ρ.ints 4 = ρ.ints 1 - d ∧ Word 64 (ρ.ints 4) := by
  simp only [recur,holds_append,rec_iff,asNum_iff,dec,E.eval]

theorem branch_iff : Holds ρ (branch n l).facts ↔
    (Input ρ n ∧ ρ.flags 3 = decide (ρ.ints 1 < ↑l)) ∧ ρ.flags 3 = true := by
  simp only [branch,branchStart,holds_append,inputs_iff,holds_one,test,E.eval]
  rfl

theorem helper_iff (bound : q.Bounded) : Valid (q.arg q.dst).helper ↔
    q.pos = 0 ∧ (match q.source with | .get _ k => k = 0 | _ => True) := by
  constructor
  · intro h
    obtain ⟨zero,_,src⟩ := ArrayCall.Shape.first h
    refine ⟨zero,?_⟩
    simp only [Shape.arg] at src
    cases a : q.source <;> simp [a] at src ⊢
    exact src.1
  · rintro ⟨zero,which⟩
    have legal := bound.2.2.2.2.2.2
    unfold ArrayCall.Shape.helper
    apply valid_cons.mpr
    constructor
    · intro ρ hs
      have first := (holds_cons.mp (holds_append.mp hs).2).1
      simp only [row,Shape.arg,zero]
      exact first
    · simp only [Shape.arg]
      split <;> try exact valid_nil
      · rename_i i k src
        rw [src] at which legal
        have eq : i = 1 := by split at legal <;> grind
        rw [show k = 0 from which,eq]
        refine valid_cons.mpr ⟨?_,valid_nil⟩
        intro ρ hs
        have found := (holds_cons.mp (holds_cons.mp (holds_append.mp (holds_append.mp hs).1).2).2).1
        exact found

end Makoto.S1.Cross
