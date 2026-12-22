import ForestFlow

/-! Track every array length across mixed calls and guarded joins. The
caller receives *arbitrary* replies of the specified length. Unselected
arms need not satisfy any of their internal constraints. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Vars Facts test someTest)
open Chain (Chosen edges_iff choose_iff)

def Lengths (ρ : Env) (ns : List Nat) (rs : Nat → Nat) :=
  ∀ j, j < ns.length → (ρ.lists (rs j)).length = size ns j

variable {ρ : Env} {ns : List Nat} {g : Call} {s : Cursor} {n i u t : Nat}
  {a b d : Piece} {js : List Nat} {hs : Facts} {c : Code}

theorem after_iff :
    Holds ρ (s.after n i g) ↔
      (Holds ρ (s.alloc n) ∧ (ρ.options (s.base+1) ≠ none →
        Holds ρ (Cross.unpack s.base ++ s.ranges i g ++ s.restore g))) ∧
      Chosen ρ (s.base+1) (s.root g.a.root) (g.left (s.base+17)) (g.left (s.base+19)) ∧
      Chosen ρ (s.base+1) (s.root g.c.root) (g.right (s.base+17)) (g.right (s.base+19)) := by
  simp only [Cursor.after,holds_append,edges_iff]
  split <;> simp only [holds_append,choose_iff,someTest,E.eval,Chosen] <;>
    cases ρ.options (s.base+1) <;> simp [and_comm]

theorem restore_lengths (rng : Holds ρ (s.ranges i g)) (ret : Holds ρ (s.restore g)) :
    (ρ.lists (g.left (s.base+17))).length = (ρ.lists (s.root g.a.root)).length ∧
    (ρ.lists (g.right (s.base+17))).length = (ρ.lists (s.root g.c.root)).length := by
  simp only [Cursor.ranges,Arg.facts,holds_append] at rng
  obtain ⟨⟨⟨_,a⟩,_⟩,_,c⟩ := rng
  obtain ⟨⟨_,alo⟩,_,aord,ahi⟩ := Cross.bounds_iff.mp a
  obtain ⟨⟨_,clo⟩,_,cord,chi⟩ := Cross.bounds_iff.mp c
  simp only [Cursor.restore,holds_cons,holds_nil,and_true] at ret
  obtain ⟨_,_,_,_,la,lc,ua,uc⟩ := ret
  rw [show ρ.lists (g.left (s.base+17)) = _ from ua,
      show ρ.lists (g.right (s.base+17)) = _ from uc]
  exact ⟨splice_size alo.1 aord ahi la,splice_size clo.1 cord chi lc⟩

theorem after_lengths (pre : Lengths ρ ns s.root) (h : Holds ρ (s.after n i g)) :
    Lengths ρ ns (s.step g).root := by
  obtain ⟨⟨_,yes⟩,a,c⟩ := after_iff.mp h
  have len (ok : ρ.options (s.base+1) ≠ none) := by
    obtain ⟨before,after⟩ := holds_append.mp (yes ok)
    exact restore_lengths (holds_append.mp before).2 after
  intro j hj
  simp only [Cursor.step]
  split
  · subst j
    by_cases skip : ρ.options (s.base+1) = none
    · rw [a.2 skip]; exact pre _ hj
    · rw [a.1 skip,(len skip).1]; exact pre _ hj
  split
  · subst j
    by_cases skip : ρ.options (s.base+1) = none
    · rw [c.2 skip]; exact pre _ hj
    · rw [c.1 skip,(len skip).2]; exact pre _ hj
  exact pre _ hj

theorem choices_iff {y z : Cursor} :
    Holds ρ (choices js u y z) ↔ ∀ j ∈ js,
      (ρ.flags u = true → ρ.lists (z.base+js.idxOf j) = ρ.lists (y.root j)) ∧
      (ρ.flags u = false → ρ.lists (z.base+js.idxOf j) = ρ.lists (z.root j)) := by
  unfold choices
  constructor
  · intro h j hj
    exact (choose_iff (x := test u true) (y := test u false)).mp
      (fun x m => h x (List.mem_flatMap.mpr ⟨j,hj,m⟩))
  · intro h x m
    obtain ⟨j,hj,xm⟩ := List.mem_flatMap.mp m
    exact (choose_iff (ρ := ρ) (x := test u true) (y := test u false) (old := z.root j) (new := y.root j) (dst := z.base+js.idxOf j)).mpr (h j hj) x xm

theorem guarded_iff :
    Holds ρ (hs.map (E.imp (test u false))) ↔ (ρ.flags u = false → Holds ρ hs) := by
  constructor
  · exact fun h e x m => (show ρ.flags u = false → x.eval ρ 0 from
      h _ (List.mem_map_of_mem m)) e
  · intro h x m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact fun e => h e y hy

theorem join_iff :
    Holds ρ (s.join i t js a b d).facts ↔
      ρ.flags s.base = decide (ρ.ints i < ↑t) ∧
      (ρ.flags s.base = true → Holds ρ a.facts) ∧
      (ρ.flags s.base = false → Holds ρ d.facts) ∧
      Holds ρ (choices js s.base a.next d.next) := by
  simp only [Cursor.join,holds_append,Cross.holds_one,edges_iff,guarded_iff]
  simp only [Multi.guardFact,test,E.eval]
  cases ρ.flags s.base <;> simp [and_assoc]

theorem join_lengths
    (yes : Holds ρ a.facts → Lengths ρ ns a.next.root)
    (no : Holds ρ d.facts → Lengths ρ ns d.next.root)
    (h : Holds ρ (s.join i t (modified ns.length a.next d.next) a b d).facts) :
    Lengths ρ ns (merge (modified ns.length a.next d.next) a.next d.next).root := by
  obtain ⟨_,p,q,arms⟩ := join_iff.mp h
  intro j hj
  simp only [merge]
  split
  · rename_i inside
    have eq := choices_iff.mp arms j inside
    cases flag : ρ.flags s.base with
    | true => rw [eq.1 flag]; exact yes (p flag) j hj
    | false => rw [eq.2 flag]; exact no (q flag) j hj
  · rename_i outside
    have eq : a.next.root j = d.next.root j := by simpa [modified,hj] using outside
    cases flag : ρ.flags s.base with
    | true => exact yes (p flag) j hj
    | false => rw [eq]; exact no (q flag) j hj

theorem Code.lengths (pre : Lengths ρ ns s.root)
    (run : Holds ρ (c.gen ns.length i s).facts) :
    Lengths ρ ns (c.gen ns.length i s).next.root := by
  induction c generalizing s with
  | done => exact pre
  | call g rest ih =>
    obtain ⟨h,t⟩ := holds_append.mp run
    exact ih (s := s.step g) (after_lengths pre h) t
  | branch cap y z more left right cont =>
    rw [gen] at run ⊢
    obtain ⟨h,t⟩ := holds_append.mp run
    apply cont _ t
    apply join_lengths _ _ h
    · exact left (s := s.enter) pre
    · exact right (s := { (y.gen ns.length i s.enter).next with root := s.root }) pre

end Makoto.S1.Forest
