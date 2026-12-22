import BlendNestedPaint

/-! After intervening calls, decline every allocation and carry the exact
requested arrays forward. For an exited loop the cut value is zero.
Its variables occupy only the exit prefix, irrespective of body size. -/
namespace Makoto.S1.Blend.Nested
open Projection
open Forest (Cursor Piece after_iff)
open Multi (Cell Fills fills_cons fills_append scalar bit fit)
open Chain (pick)

variable {q : Shape} {high : Bool} {ρ : Env} {s : Cursor} {f : Paint} {a b : Piece}
  {i k n : Nat} {g : Forest.Call}

def Skip (q : Shape) (high : Bool) (f : Paint) (i k : Nat) (s : Cursor) (p : Piece) :=
  ∃ xs : List Cell, s.base + xs.length = p.next.base ∧
    ∀ (ρ : Env) (u : Nat), p.next.base ≤ u → Inputs q high ρ → ρ.ints i = ↑k →
      Painted ρ f q.sizes s.root → Fills ρ s.base xs →
      Holds (pick ρ u) p.facts ∧ Painted ρ f q.sizes p.next.root

theorem Skip.seq (h : Skip q high f i k s a) (tail : Skip q high f i k a.next b) :
    Skip q high f i k s (a.seq b) := by
  obtain ⟨xs,width,f⟩ := h
  obtain ⟨ys,len,t⟩ := tail
  refine ⟨xs ++ ys,by simp only [List.length_append,← Nat.add_assoc,width,len,Piece.seq],?_⟩
  intro τ v after inputs idx roots lay
  obtain ⟨l,r⟩ := fills_append.mp lay
  rw [width] at r
  change b.next.base ≤ v at after
  obtain ⟨prefix₀,out⟩ := f τ v (by omega) inputs idx roots l
  obtain ⟨more,last⟩ := t τ v after inputs idx out r
  exact ⟨holds_append.mpr ⟨prefix₀,more⟩,last⟩

theorem single_skip (ok : g.Bounded q.sizes.length) :
    Skip q high f i k s (s.single q.sizes.length i g) := by
  let x := image f q.sizes g.a.root
  let y := image f q.sizes g.c.root
  let pair : List Cell := if g.a.root < g.c.root then [{bytes := x},{bytes := y}]
    else [{bytes := y},{bytes := x}]
  refine ⟨List.replicate 19 (scalar 0) ++ pair,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,pair]
    split <;> rfl
  intro τ v after _ _ roots lay
  change s.base+21 ≤ v at after
  have e : (pick τ v).options s.base = none := by
    simp [pick]; omega
  have off : (pick τ v).options (s.base+1) = none := by
    simp [pick]; omega
  have slots := (fills_append.mp lay).2
  rw [List.length_replicate] at slots
  have pairOk : τ.lists (g.left (s.base+19)) = x ∧
      τ.lists (g.right (s.base+19)) = y := by
    unfold pair at slots
    split at slots
    · rename_i h
      simp only [fills_cons] at slots
      simpa [Forest.Call.left,Forest.Call.right,h] using And.intro slots.1.2.2 slots.2.1.2.2
    · rename_i h
      simp only [fills_cons] at slots
      simpa [Forest.Call.left,Forest.Call.right,h] using And.intro slots.2.1.2.2 slots.1.2.2
  obtain ⟨a,c⟩ := pairOk
  constructor
  · apply after_iff.mpr
    refine ⟨⟨?_,fun on => False.elim (on off)⟩,?_,?_⟩
    · simp [Cursor.alloc,holds_cons,holds_nil,E.eval,e,off]
    · exact ⟨fun on => False.elim (on off),fun _ => a.trans (roots _ ok.1.1).symm⟩
    · exact ⟨fun on => False.elim (on off),fun _ => c.trans (roots _ ok.2.2.1.1).symm⟩
  · intro j hj
    simp only [Cursor.single,Cursor.step]
    split
    · subst j; exact a
    split
    · subst j; exact c
    exact roots _ hj

variable {a : Dispatch.Cut}

theorem Inputs.seed_eq (inputs : Inputs q high ρ) (flag : Bool) :
    ρ.ints (seed flag q.sizes.length (q.sizes.length+2)) = ↑(seed flag (start q high) q.m) := by
  cases flag
  · exact inputs.i
  · exact inputs.j

theorem seed_small (bound : q.Bounded) (flag : Bool) : seed flag (start q high) q.m < 2^64 := by
  cases flag
  · exact Nat.lt_of_le_of_lt (start_ok bound).2 bound.2.1
  · exact bound.2.2.1

theorem init_ok (eq : a.ns = q.sizes) (bound : q.Bounded)
    (inputs : Inputs q high ρ) (val : ρ.ints a.s.base = ↑(seed a.second (start q high) q.m)) (u : Nat) :
    Holds (pick ρ u) a.init := by
  apply Cross.asNum_iff.mpr
  change ρ.ints a.s.base = ρ.ints (seed a.second a.ns.length (a.ns.length+2)) ∧
    Word 64 (ρ.ints a.s.base)
  rw [eq,val,inputs.seed_eq]
  exact ⟨rfl,fit (seed_small bound a.second)⟩

def values (a : Dispatch.Cut) (q : Shape) (high : Bool) (f : Paint) (n : Nat) :=
  scalar (seed a.second (start q high) q.m) ::
    (cells f a.ns a.js ++ [scalar n,bit (decide (n > 0))])

theorem width (a : Dispatch.Cut) :
    a.s.base + (values a q high f n).length = a.r+2 := by
  simp [values,cells,Dispatch.Cut.r]
  omega

theorem model (eq : a.ns = q.sizes) (bound : q.Bounded)
    (le : n ≤ a.cap) (lim : a.cap < 2^64)
    (inputs : Inputs q high ρ)
    (retained : ∀ j, j < q.sizes.length → j ∉ a.js → ρ.lists (a.s.root j) = image f q.sizes j)
    (lay : Fills ρ a.s.base (values a q high f n)) (u : Nat) :
    Holds (pick ρ u) (a.cut (decide (n > 0))) ∧
    Painted ρ f q.sizes a.root ∧ ρ.ints a.r = ↑n := by
  obtain ⟨val,more⟩ := fills_cons.mp lay
  obtain ⟨arr,last⟩ := fills_append.mp more
  rw [show (cells f a.ns a.js).length = a.js.length by simp [cells]] at last
  obtain ⟨counter,h⟩ := fills_cons.mp last
  have num : ρ.ints a.r = ↑n := counter.1
  have flag : ρ.flags (a.r+1) = decide (n > 0) := (fills_cons.mp h).1.2.1
  refine ⟨holds_append.mpr ⟨holds_append.mpr ⟨init_ok (a := a) eq bound inputs val.1 _,
    Grid.cutFacts_iff.mpr ?_⟩,Grid.counter_iff.mpr ?_⟩,?_,num⟩
  · intro j mem
    change Projection.Array _ (ρ.lists _)
    rw [cells_at arr mem]
    exact image_ok
  · simp only [pick,num,flag]
    exact ⟨fit (Nat.lt_of_le_of_lt le lim),Int.ofNat_le.mpr le,by simp,True.intro⟩
  intro j hj
  unfold Dispatch.Cut.root
  split
  · rw [← eq]
    exact cells_at arr (by assumption)
  exact retained j hj (by assumption)

theorem exit_skip {a : Cut} {part : Piece} (eq : a.ns = q.sizes) (bound : q.Bounded)
    (lim : a.cap < 2^64) : Skip q high f i k a.s (a.block part) := by
  refine ⟨values a.toCut q high f 0,width _,?_⟩
  intro τ u _ inputs _ roots lay
  have h := model (a := a.toCut) eq bound (Nat.zero_le _) lim inputs (fun j lt _ => roots j lt) lay u
  exact ⟨h.1,h.2.1⟩

end Makoto.S1.Blend.Nested
