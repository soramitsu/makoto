import DataRankedVectors

/-! Record which binders contain the previous vector or one of
    its elements. Shadowing removes the previous fact. Additional
    lets may contain arbitrary expressions. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Vectors
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Facts where
  vector : Nat → Bool
  scalar : Nat → Bool

def noneKnown : Facts := ⟨fun _ => false,fun _ => false⟩
def previous (i : Nat) : Facts := ⟨fun j => j == i,fun _ => false⟩

def word (r : Facts) : Spec → Bool
  | ⟨.Bound j,_,_⟩ => r.scalar j
  | ⟨.Machine .AddWrap .U32 [_,_],_,_⟩ | ⟨.Machine .AddWrap .U64 [_,_],_,_⟩ => true
  | ⟨.SeqIndex ⟨.View ⟨.Bound j,_,_⟩,_,_⟩ _,.Int .U32,_⟩
  | ⟨.SeqIndex ⟨.View ⟨.Bound j,_,_⟩,_,_⟩ _,.Int .U64,_⟩ => r.vector j
  | _ => false

def put (r : Facts) (i : Nat) (e : Spec) : Facts :=
  ⟨fun j => j != i && r.vector j,fun j => if j = i then word r e else r.scalar j⟩

def result (n : Nat) (r : Facts) : Spec → Bool
  | ⟨.Let b a e,_,_⟩ => result n (put r b.id a) e
  | ⟨.Array elems,_,_⟩ => elems.length == n && elems.all (word r)
  | _ => false

structure Valid (p : Program) (n : Nat) (r : Facts) (v : View) : Prop where
  vector : ∀ i, r.vector i = true → v.bound i ∈ vectors (alphabet p) n
  scalar : ∀ i, r.scalar i = true → v.bound i ∈ alphabet p

variable {p : Program} {M : Meaning} {n i : Nat} {r : Facts} {e : Spec} {v : View}

theorem arbitrary (p : Program) (n : Nat) (v : View) : Valid p n noneKnown v :=
  ⟨fun _ h => by contradiction,fun _ h => by contradiction⟩

theorem given {y : Image} (inSet : y ∈ vectors (alphabet p) n) (v : View) (i : Nat) :
    Valid p n (previous i) (v.bind i y) := by
  refine ⟨?_,fun _ h => by contradiction⟩
  intro j hit
  have eq : j = i := eq_of_beq hit
  simpa [View.bind,eq] using inSet

theorem member (h : Valid p n r v) (ok : word r e = true) :
    @mean M p v e ∈ alphabet p := by
  unfold word at ok
  split at ok <;> try contradiction
  · rw [mean]
    exact h.scalar _ ok
  · simp only [mean]
    exact add32 _ _ _
  · simp only [mean]
    exact add64 _ _ _
  · simp only [mean]
    exact retrieve (h.vector _ ok) _ (List.mem_cons_of_mem _ List.mem_cons_self) _
  · simp only [mean]
    exact retrieve (h.vector _ ok) _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _

theorem bind (h : Valid p n r v) (i : Nat) (e : Spec) :
    Valid p n (put r i e) (v.bind i (@mean M p v e)) := by
  constructor
  · intro j hit
    simp [put] at hit
    simpa [View.bind,hit.1] using h.vector j hit.2
  · intro j hit
    by_cases eq : j = i
    · simp [put,eq] at hit
      simpa [View.bind,eq] using member (M := M) h hit
    · simp [put,eq] at hit
      simpa [View.bind,eq] using h.scalar j hit

theorem list (h : Valid p n r v) {es : List Spec} (ok : es.all (word r) = true) :
    (@means M p v es).length = es.length ∧ ∀ x ∈ @means M p v es, x ∈ alphabet p := by
  induction es with
  | nil => simp [means]
  | cons a es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨sz,rest⟩ := ih ok.2
    simp only [means,List.length_cons,sz,List.forall_mem_cons]
    exact ⟨True.intro,member h ok.1,rest⟩

theorem bounded (h : Valid p n r v) (ok : result n r e = true) :
    @mean M p v e ∈ vectors (alphabet p) n := by
  fun_induction result n r e generalizing v
  case case1 _ _ _ _ _ _ ih =>
    simp only [mean]
    exact ih (bind h _ _) ok
  case case2 =>
    obtain ⟨sz,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨len,each⟩ := list (M := M) h all
    simp only [mean]
    exact build (len.trans (eq_of_beq sz)) each
  case case3 => contradiction

#print axioms given
#print axioms member
#print axioms bind
#print axioms bounded
end Makoto.S1.Raw.Full.Goal.Ranked.Vectors
