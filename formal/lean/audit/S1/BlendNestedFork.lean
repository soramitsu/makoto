import BlendNestedSkip

/-! Build a total environment even for a fork with an unreachable arm.
Only the selected arm has to satisfy its guarded facts. The unused
binders still determine the ordinal of the next declaration. -/
namespace Makoto.S1.Blend.Nested
open Projection
open Forest (Cursor Piece size modified choices_iff join_iff merge)
open Multi (Cell Fills fills_cons fills_append scalar bit fit)
open Chain (pick)

variable {q : Shape} {high : Bool} {ρ : Env} {s : Cursor} {f : Paint} {x y z : Piece}
  {i k r o t d : Nat} {p : Piece} {c : Code} {u : Band} {hist : List Test}

def testAt (f : Paint) (r k o t : Nat) := decide ((f r (k+o)).val < t)
def sample (f : Paint) (r k o t : Nat) :=
  [scalar (k+o),scalar (k+o),{ number := (f r (k+o)).val },bit (testAt f r k o t)]

theorem sample_ok (b : q.Bounded) (root : r < q.sizes.length)
    (safe : k+o < size q.sizes r)
    (idx : ρ.ints i = ↑k) (roots : Painted ρ f q.sizes s.root)
    (lay : Fills ρ s.base (sample f r k o t)) (v : Nat) :
    Holds (pick ρ v) (load s i r o).facts ∧
    ρ.flags (s.base+3) = decide (ρ.ints (s.base+2) < ↑t) ∧
    ρ.flags (s.base+3) = testAt f r k o t := by
  simp only [sample,fills_cons,Cell.read,bit,scalar] at lay
  obtain ⟨⟨w,_⟩,⟨x,_⟩,⟨byte,_⟩,⟨_,flag,_⟩,_⟩ := lay
  have small := Forest.array_size_bound b.1 root
  have wordOk := fit (k := k+o) (by omega)
  refine ⟨?_,by rw [flag,byte]; rfl,flag⟩
  simp only [load,Dispatch.load,holds_append,Cross.asNum_iff,holds_cons,holds_nil,and_true,
    word_iff,Cross.add,E.eval,pick,idx,w,x,byte,roots r root]
  have len : Makoto.Seq.len (image f q.sizes r) = ↑(size q.sizes r) := by
    simp [Makoto.Seq.len,image]
  rw [image_get safe,len]
  have : 0 ≤ (f r (k+o)).val ∧ (f r (k+o)).val ≤ 255 := (f r (k+o)).property
  exact ⟨⟨⟨Int.natCast_add ..,wordOk⟩,True.intro,wordOk⟩,Int.ofNat_lt.mpr safe,rfl,
    by unfold Word; omega⟩

theorem grows : s.base ≤ (c.gen q.sizes i d s).next.base := by
  induction c generalizing s i d with
  | done => exact Nat.le_refl _
  | call g more ih =>
    exact Nat.le_trans (show s.base ≤ s.base+21 by omega) (ih (s := s.step g))
  | loop b cap j body more _ ih =>
    apply Nat.le_trans _ (ih (s := _) (i := i) (d := d+1+body.loops))
    simp only [Cut.outside,Dispatch.Cut.r]
    omega
  | branch r o t a b more left right tail =>
    rw [Code.gen]
    let read := load s i r o
    let v := a.gen q.sizes i d read.next.enter
    have h : s.base+4 ≤ v.next.base := left (s := read.next.enter)
    have g := right (s := {v.next with root := s.root}) (i := i) (d := d+a.loops)
    apply Nat.le_trans _ (tail (i := i) (d := d+a.loops+b.loops))
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h) g) (Nat.le_add_right _ _)

theorem pad (grow : s.base ≤ p.next.base) {cond : Prop} [Decidable cond]
    (h : cond → Skip q high f i k s p) :
    ∃ xs : List Cell, s.base + xs.length = p.next.base ∧
      ∀ (τ : Env) (v : Nat), p.next.base ≤ v → Inputs q high τ → τ.ints i = ↑k →
        Painted τ f q.sizes s.root → Fills τ s.base xs → cond →
        Holds (pick τ v) p.facts ∧ Painted τ f q.sizes p.next.root := by
  by_cases b : cond
  · obtain ⟨xs,len,ok⟩ := h b
    exact ⟨xs,len,fun τ v hv inp idx roots lay _ => ok τ v hv inp idx roots lay⟩
  exact ⟨List.replicate (p.next.base-s.base) default,by simp; omega,
    fun _ _ _ _ _ _ _ proof => False.elim (b proof)⟩

theorem fork_skip (b : q.Bounded) (root : r < q.sizes.length)
    (safe : k+o < size q.sizes r)
    (wx : s.base+4 ≤ x.next.base) (wz : x.next.base ≤ z.next.base)
    (left : testAt f r k o t = true → Skip q high f i k (load s i r o).next.enter x)
    (right : testAt f r k o t = false → Skip q high f i k {x.next with root := s.root} z) :
    Skip q high f i k s ((load s i r o).seq ((load s i r o).next.join (s.base+2) t
      (modified q.sizes.length x.next z.next) x y z)) := by
  let js := modified q.sizes.length x.next z.next
  obtain ⟨xs,width,h⟩ := pad wx left
  obtain ⟨ys,len,g⟩ := pad (s := {x.next with root := s.root}) wz right
  change s.base+4+xs.length = x.next.base at width
  change x.next.base+ys.length = z.next.base at len
  refine ⟨sample f r k o t ++ (xs ++ ys ++ cells f q.sizes js),?_,?_⟩
  · change _ = z.next.base + js.length
    simp only [List.length_append,cells,List.length_map,show (sample f r k o t).length = 4 by rfl]
    omega
  intro τ u later inputs idx roots lay
  change z.next.base + js.length ≤ u at later
  obtain ⟨test,arms⟩ := fills_append.mp lay
  obtain ⟨loadOk,flag,current⟩ := sample_ok b root safe idx roots test u
  obtain ⟨both,slots⟩ := fills_append.mp arms
  change Fills τ (s.base+4+_) _ at slots
  rw [List.length_append,← Nat.add_assoc,width,len] at slots
  obtain ⟨one,two⟩ := fills_append.mp both
  change Fills τ (s.base+4+xs.length) _ at two
  rw [width] at two

  have yes (take : τ.flags (s.base+3) = true) :=
    h τ u (by omega) inputs idx roots one (current.symm.trans take)
  have no (take : τ.flags (s.base+3) = false) :=
    g τ u (by omega) inputs idx roots two (current.symm.trans take)
  refine ⟨holds_append.mpr ⟨loadOk,join_iff.mpr ⟨flag,fun t => (yes t).1,fun t => (no t).1,
    choices_iff.mpr ?_⟩⟩,?_⟩
  · intro j mem
    have hj := List.mem_range.mp (List.mem_filter.mp mem).1
    exact ⟨fun t => (cells_at slots mem).trans ((yes t).2 j hj).symm,
      fun t => (cells_at slots mem).trans ((no t).2 j hj).symm⟩
  · intro j hj
    simp only [Piece.seq,Cursor.join,merge]
    split
    · exact cells_at slots (by assumption)
    rename_i out
    have eq : x.next.root j = z.next.root j := by simpa [modified,hj] using out
    cases side : τ.flags (s.base+3) with
    | true => exact (yes side).2 j hj
    | false => rw [eq]; exact (no side).2 j hj

theorem skip_assoc (h : Skip q high f i k s ((x.seq y).seq z)) :
    Skip q high f i k s (x.seq (y.seq z)) := by
  obtain ⟨xs,width,ok⟩ := h
  refine ⟨xs,width,?_⟩
  intro τ u later inputs idx roots lay
  simpa only [Piece.seq,List.append_assoc] using ok τ u later inputs idx roots lay

theorem skip (bound : q.Bounded) (ord : c.Bounded q.sizes.length q.factors.length)
    (maxK : k ≤ u.hi) (ag : Agree f k hist) (safe : c.Accept q u hist) :
    Skip q high f i k s (c.gen q.sizes i d s) := by
  induction c generalizing hist s d with
  | done => exact ⟨[],rfl,fun _ _ _ _ _ roots _ => ⟨holds_nil _,roots⟩⟩
  | call g _ ih =>
    exact (single_skip ord.1).seq (ih ord.2 (ag.keep _) safe.2)
  | loop b v j body more _ right =>
    let a : Cut := ⟨⟨q.sizes,cuts q.sizes.length body,s,b,v,d⟩,i,j⟩
    exact Skip.seq (exit_skip (a := a) rfl bound ord.1)
      (right ord.2.2.2 (ag.keep _) safe.2.2)
  | branch r o t yes no more left right tail =>
    obtain ⟨root,_,_,_,byes,bno,bmore⟩ := ord
    obtain ⟨ready,go,stop,rest⟩ := safe
    rw [Code.gen]
    apply skip_assoc
    refine Skip.seq (fork_skip bound root (by omega)
      (grows (s := (load s i r o).next.enter))
      (grows (s := {(yes.gen q.sizes i d (load s i r o).next.enter).next with root := s.root})) ?_ ?_)
      (tail bmore (ag.keep _) rest)
    · intro h
      obtain ⟨can,now⟩ := ag.observe (r := r) (o := o) (t := t) h
      exact left byes now (go can)
    intro h
    obtain ⟨can,now⟩ := ag.observe (r := r) (o := o) (t := t) h
    exact right bno now (stop can)

end Makoto.S1.Blend.Nested
