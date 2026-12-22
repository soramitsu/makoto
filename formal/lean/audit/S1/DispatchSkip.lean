import DispatchPaint

/-! Construct binder values for guards and cuts. A probe may demand a
particular outcome at a new guard without disturbing enclosing tests.
At a join we allocate both arms' declarations and use the selected values. -/
namespace Makoto.S1.Dispatch
open Projection
open Multi (Cell Fills fills_cons fills_append bit scalar fit)
open Forest (Cursor Piece size modified choices_iff join_iff merge)
open Chain (pick)

variable {ρ : Env} {q : Shape} {f : Palette} {s : Cursor} {i k r o t d n : Nat}
  {x y z : Piece} {a : Cut} {c : Code}

def sample (f : Palette) (r k o : Nat) :=
  [scalar (k+o),scalar (k+o),scalar (dye f r),bit (f r)]

theorem sample_ok (b : q.Bounded) (root : r < q.sizes.length)
    (lo : 0 < t) (hi : t < 256) (safe : k+o < size q.sizes r)
    (idx : ρ.ints i = ↑k) (roots : Painted ρ f q.sizes s.root)
    (lay : Fills ρ s.base (sample f r k o)) (u : Nat) :
    Holds (pick ρ u) (load s i r o).facts ∧
    ρ.flags (s.base+3) = decide (ρ.ints (s.base+2) < ↑t) ∧
    ρ.flags (s.base+3) = f r := by
  simp only [sample,fills_cons,Cell.read,bit,scalar] at lay
  obtain ⟨⟨v,_⟩,⟨w,_⟩,⟨byte,_⟩,⟨_,flag,_⟩,_⟩ := lay
  have small := Forest.array_size_bound b.1 root
  have wordOk := fit (k := k+o) (by omega)
  refine ⟨?_,by rw [flag,byte,dye_cmp lo hi],flag⟩
  simp only [load,holds_append,Cross.asNum_iff,holds_cons,holds_nil,and_true,
    word_iff,Cross.add,E.eval,pick,idx,v,w,byte,roots r root]
  have atR : Makoto.Seq.get (color f q.sizes r) (↑(k+o)) = ↑(dye f r) :=
    Grid.paint_get safe
  have len : Makoto.Seq.len (color f q.sizes r) = ↑(size q.sizes r) := by
    simp [Makoto.Seq.len,color,Grid.paint]
  rw [atR,len]
  have := dye_small f r
  exact ⟨⟨⟨Int.natCast_add ..,wordOk⟩,True.intro,wordOk⟩,Int.ofNat_lt.mpr safe,rfl,
    by unfold Word; omega⟩

theorem fork_skip (b : q.Bounded) (root : r < q.sizes.length)
    (lo : 0 < t) (hi : t < 256) (safe : k+o < size q.sizes r)
    (left : Skip q f i k (load s i r o).next.enter x)
    (right : Skip q f i k {x.next with root := s.root} z) :
    Skip q f i k s ((load s i r o).seq ((load s i r o).next.join (s.base+2) t
      (modified q.sizes.length x.next z.next) x y z)) := by
  let js := modified q.sizes.length x.next z.next
  obtain ⟨xs,width,h⟩ := left
  obtain ⟨ys,len,g⟩ := right
  change s.base+4+xs.length = x.next.base at width
  change x.next.base+ys.length = z.next.base at len
  refine ⟨sample f r k o ++ (xs ++ ys ++ cells f q.sizes js),?_,?_⟩
  · change _ = z.next.base + js.length
    simp only [List.length_append,cells,List.length_map,show (sample f r k o).length = 4 by rfl]
    omega
  intro τ u later inputs idx roots lay
  change z.next.base + js.length ≤ u at later
  obtain ⟨test,arms⟩ := fills_append.mp lay
  obtain ⟨loadOk,flag,_⟩ := sample_ok b root lo hi safe idx roots test u
  obtain ⟨both,slots⟩ := fills_append.mp arms
  change Fills τ (s.base+4+_) _ at slots
  rw [List.length_append,← Nat.add_assoc,width,len] at slots
  obtain ⟨one,two⟩ := fills_append.mp both
  change Fills τ (s.base+4+xs.length) _ at two
  rw [width] at two
  obtain ⟨yes,first⟩ := h τ u (by omega) inputs idx roots one
  obtain ⟨no,last⟩ := g τ u (by omega) inputs idx roots two
  refine ⟨holds_append.mpr ⟨loadOk,join_iff.mpr ⟨flag,fun _ => yes,fun _ => no,
    choices_iff.mpr ?_⟩⟩,?_⟩
  · intro j mem
    have hj := List.mem_range.mp (List.mem_filter.mp mem).1
    exact ⟨fun _ => (cells_at slots mem).trans (first j hj).symm,
      fun _ => (cells_at slots mem).trans (last j hj).symm⟩
  · intro j hj
    simp only [Piece.seq,Cursor.join,merge]
    split
    · exact cells_at slots (by assumption)
    exact first j hj

theorem Inputs.seed_eq (inputs : Inputs q ρ) (flag : Bool) :
    ρ.ints (seed flag q.sizes.length (q.sizes.length+2)) = ↑(seed flag q.l q.m) := by
  cases flag
  · exact inputs.i
  · exact inputs.j

theorem seed_small (bound : q.Bounded) (flag : Bool) : seed flag q.l q.m < 2^64 := by
  cases flag
  · exact bound.2.1
  · exact bound.2.2.1

theorem Cut.init_ok (eq : a.ns = q.sizes) (bound : q.Bounded)
    (inputs : Inputs q ρ) (val : ρ.ints a.s.base = ↑(seed a.second q.l q.m)) (u : Nat) :
    Holds (pick ρ u) a.init := by
  apply Cross.asNum_iff.mpr
  change ρ.ints a.s.base = ρ.ints (seed a.second a.ns.length (a.ns.length+2)) ∧
    Word 64 (ρ.ints a.s.base)
  rw [eq,val,inputs.seed_eq]
  exact ⟨rfl,fit (seed_small bound a.second)⟩

def Cut.values (a : Cut) (q : Shape) (f : Palette) (n : Nat) :=
  scalar (seed a.second q.l q.m) ::
    (cells f a.ns a.js ++ [scalar n,bit (decide (n > 0))])

theorem Cut.width (a : Cut) :
    a.s.base + (a.values q f n).length = a.r+2 := by
  simp [values,cells,r]
  omega

theorem Cut.model (eq : a.ns = q.sizes) (bound : q.Bounded)
    (le : n ≤ a.cap) (lim : a.cap < 2^64)
    (inputs : Inputs q ρ)
    (retained : ∀ j, j < q.sizes.length → j ∉ a.js → ρ.lists (a.s.root j) = color f q.sizes j)
    (lay : Fills ρ a.s.base (a.values q f n)) (u : Nat) :
    Holds (pick ρ u) (a.cut (decide (n > 0))) ∧
    Painted ρ f q.sizes a.root ∧ ρ.ints a.r = ↑n := by
  obtain ⟨val,more⟩ := fills_cons.mp lay
  obtain ⟨arr,last⟩ := fills_append.mp more
  rw [show (cells f a.ns a.js).length = a.js.length by simp [cells]] at last
  obtain ⟨counter,h⟩ := fills_cons.mp last
  have num : ρ.ints a.r = ↑n := counter.1
  have flag : ρ.flags (a.r+1) = decide (n > 0) := (fills_cons.mp h).1.2.1
  refine ⟨holds_append.mpr ⟨holds_append.mpr ⟨a.init_ok eq bound inputs val.1 _,
    Grid.cutFacts_iff.mpr ?_⟩,Grid.counter_iff.mpr ?_⟩,?_,num⟩
  · intro j mem
    change Projection.Array _ (ρ.lists _)
    rw [cells_at arr mem]
    exact Grid.paint_ok (dye_small f j)
  · simp only [pick,num,flag]
    exact ⟨fit (Nat.lt_of_le_of_lt le lim),Int.ofNat_le.mpr le,by simp,True.intro⟩
  intro j hj
  unfold root
  split
  · rw [← eq]
    exact cells_at arr (by assumption)
  exact retained j hj (by assumption)

theorem skip_assoc (h : Skip q f i k s ((x.seq y).seq z)) :
    Skip q f i k s (x.seq (y.seq z)) := by
  obtain ⟨xs,width,ok⟩ := h
  refine ⟨xs,width,?_⟩
  intro τ u later inputs idx roots lay
  simpa only [Piece.seq,List.append_assoc] using ok τ u later inputs idx roots lay

theorem Code.skip (bound : q.Bounded) (ord : c.Bounded q.sizes.length)
    (safe : c.Accept q k) : Skip q f i k s (c.gen q.sizes i d s) := by
  induction c generalizing s d with
  | done => exact ⟨[],rfl,fun _ _ _ _ _ roots _ => ⟨holds_nil _,roots⟩⟩
  | call g _ ih => exact (single_skip ord.1).seq (ih ord.2 safe.2)
  | loop b v body more _ right =>
    let a : Cut := ⟨q.sizes,cuts q.sizes.length body,s,b,v,d⟩
    refine Skip.seq ?_ (right ord.2.2 safe.2.2)
    refine ⟨a.values q f 0,a.width,?_⟩
    intro τ u _ inputs _ roots lay
    have h := a.model rfl bound (Nat.zero_le _) ord.1 inputs (fun j lt _ => roots j lt) lay u
    exact ⟨h.1,h.2.1⟩
  | branch r o t y z more left right tail =>
    obtain ⟨root,_,lo,hi,byes,bno,bmore⟩ := ord
    obtain ⟨ready,yes,no,rest⟩ := safe
    rw [gen]
    apply skip_assoc
    exact (fork_skip bound root lo hi ready (left byes yes) (right bno no)).seq (tail bmore rest)

end Makoto.S1.Dispatch
