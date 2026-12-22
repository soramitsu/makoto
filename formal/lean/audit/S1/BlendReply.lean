import BlendActualCall

namespace Makoto.S1.Blend.Actual
open Projection
open Forest (Cursor Roots size)
open Multi (Cell Fills fills_cons fills_append scalar)

variable {q : Shape} {d : Input q} {s : Cursor} {g : Forest.Call} {a b : Roots}
  {k i u : Nat} {ρ : Env} {v : Value}

def pair (g : Forest.Call) (a : Roots) : List Cell :=
  let x : Cell := {bytes := data a g.a.root}
  let y : Cell := {bytes := data a g.c.root}
  if g.a.root < g.c.root then [x,y] else [y,x]

theorem pair_length (g : Forest.Call) (a : Roots) : (pair g a).length = 2 := by
  unfold pair
  split <;> rfl

theorem pair_ok (lay : Fills ρ u (pair g a)) :
    ρ.lists (g.left u) = data a g.a.root ∧ ρ.lists (g.right u) = data a g.c.root := by
  unfold pair at lay
  split at lay <;> rename_i h <;> simp only [fills_cons] at lay
  · simpa [Forest.Call.left,Forest.Call.right,h] using And.intro lay.1.2.2 lay.2.1.2.2
  simpa [Forest.Call.left,Forest.Call.right,h] using And.intro lay.2.1.2.2 lay.1.2.2

theorem changed_legal (d : Input q) (legal : Legal q.sizes a)
    (ord : g.Bounded q.sizes.length) (ok : g.Fits q.sizes k) :
    Legal q.sizes (g.changed k d.arg a) := by
  obtain ⟨s,st⟩ := legal
  have h : k + g.b.lo < (a g.b.root).length := by
    rw [st.len _ ord.2.1.1]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ok.2.1.1 _) ok.2.1.2
  have found := st.typed _ ord.2.1.1 _ (List.getElem_mem h)
  refine ⟨fun j => some (.array (g.changed k d.arg a j)),fun _ _ => rfl,?_,?_⟩
  · intro r lt
    simp only [Forest.Call.changed]
    split <;> try split
    all_goals simp [st.len r lt]
  intro r lt
  simp only [Forest.Call.changed]
  split
  · rw [List.getElem?_eq_getElem h]
    exact (st.typed _ lt).set _ found
  split
  · exact (st.typed _ lt).set _ ⟨_,rfl,d.small⟩
  exact st.typed _ lt

theorem restored {arg : Forest.Arg} (bound : q.Bounded)
    (la : Legal q.sizes a) (lb : Legal q.sizes b)
    (root : arg.root < q.sizes.length) (ok : arg.Fits q.sizes k)
    (eq : b arg.root = (a arg.root).set (k+arg.lo) v) :
    Slice (reply b arg k) ∧
    Makoto.Seq.len (reply b arg k) =
      Makoto.Seq.len (V2.list_slice (data a arg.root) (k+arg.lo : Nat) (k+arg.hi : Nat)) ∧
    Makoto.Seq.len (reply b arg k) = ↑(k+arg.hi : Nat) - ↑(k+arg.lo : Nat) ∧
    data b arg.root = V2.list_splice (data a arg.root) (k+arg.lo : Nat)
      (k+arg.hi : Nat) (reply b arg k) := by
  obtain ⟨wf,width⟩ := reply_ok bound lb root ok
  refine ⟨wf,?_,?_,?_⟩
  · exact congrArg (fun n : Nat => (n : Int)) (width.trans (reply_ok bound la root ok).2.symm)
  · unfold Makoto.Seq.len
    have := ok.1
    omega
  simp only [reply,data,eq,List.map_set]
  exact (splice_set _ _ (Nat.add_lt_add_left ok.1 k)).symm

set_option maxHeartbeats 1800000 in
theorem reply_facts (bound : q.Bounded) (legal : Legal q.sizes a)
    (ord : g.Bounded q.sizes.length) (ok : g.Fits q.sizes k)
    (pre : Here d s i k a ρ)
    (eq : b = g.changed k d.arg a)
    (lay : Fills ρ s.base (request d g k))
    (responses : Fills ρ (s.base+15) [{bytes := reply b g.a k},{bytes := reply b g.c k}])
    (written : Fills ρ (s.base+17) (pair g b)) :
    Holds ρ (s.ranges i g) ∧ Holds ρ (s.restore g) := by
  have len := pre.roots.lengths legal
  simp only [request,fills_append] at lay
  obtain ⟨⟨⟨_,left⟩,mid⟩,right⟩ := lay
  have l := arg_ok bound ord.1.1 ok.1 pre.idx (len _ ord.1.1) left
  have m := arg_ok bound ord.2.1.1 ok.2.1 pre.idx (len _ ord.2.1.1) mid
  have h := arg_ok bound ord.2.2.1.1 ok.2.2 pre.idx (len _ ord.2.2.1.1) right
  refine ⟨holds_append.mpr ⟨holds_append.mpr ⟨l,m⟩,h⟩,?_⟩
  have fresh : Legal q.sizes b := eq.symm ▸ changed_legal d legal ord ok
  have aa := restored bound legal fresh ord.1.1 ok.1
    (by rw [eq,Forest.Call.changed,if_pos rfl])
  have cc := restored bound legal fresh ord.2.2.1.1 ok.2.2
    (by rw [eq,Forest.Call.changed,if_neg ord.2.2.2.2.1.symm,if_pos rfl])
  obtain ⟨wa,wc⟩ := pair_ok written
  simp only [fills_cons] at responses
  obtain ⟨ra,rc,_⟩ := responses
  have bounds {arg : Forest.Arg} {j : Nat} (slots : Fills ρ j (arg.probe k)) :
      ρ.ints (j+2) = ↑(k+arg.lo : Nat) ∧ ρ.ints (j+3) = ↑(k+arg.hi : Nat) := by
    simp only [Forest.Arg.probe,fills_cons] at slots
    exact ⟨slots.2.2.1.1,slots.2.2.2.1.1⟩
  have lval : ρ.ints (s.base+5) = ↑(k+g.a.lo : Nat) ∧ ρ.ints (s.base+6) = ↑(k+g.a.hi : Nat) :=
    bounds left
  have rval : ρ.ints (s.base+13) = ↑(k+g.c.lo : Nat) ∧ ρ.ints (s.base+14) = ↑(k+g.c.hi : Nat) :=
    bounds right
  have dest : ρ.lists (s.base+16) = reply b g.c k := rc.2.2
  simp only [Cursor.restore,holds_cons,holds_nil,and_true,slice_iff,Cross.part,Chain.putBack,E.eval,
    show ρ.lists (s.base+15) = _ from ra.2.2,dest,wa,wc,lval.1,lval.2,rval.1,rval.2,
    pre.roots _ ord.1.1,pre.roots _ ord.2.2.1.1]
  exact ⟨aa.1,aa.2.1,cc.1,cc.2.1,aa.2.2.1,cc.2.2.1,aa.2.2.2,cc.2.2.2⟩

theorem Plan.call (bound : q.Bounded) (legal : Legal q.sizes a)
    (ord : g.Bounded q.sizes.length) (ok : g.Fits q.sizes k) (yes : Bool) :
    Plan d s i k a (if yes then g.changed k d.arg a else a) (s.single q.sizes.length i g) := by
  let b := if yes then g.changed k d.arg a else a
  intro P pre given
  have ask := pre.fill (request d g k) (v := s.base+15) rfl (if yes then some d.arg else none)
  have replies := ask.fill [{bytes := reply b g.a k},{bytes := reply b g.c k}] (v := s.base+17) rfl
  have write := replies.fill (pair g b) (v := s.base+19) (by rw [pair_length])
  apply (write.fill (pair g b) (v := s.base+21) (by rw [pair_length])).map
  rintro τ ⟨⟨⟨⟨h,slots,opt⟩,resp,_⟩,put,_⟩,merged,_⟩
  have ctx := given τ h
  obtain ⟨ma,mc⟩ := pair_ok merged
  refine ⟨h,Forest.after_iff.mpr ?_,ctx.input,ctx.idx,?_⟩
  · have one := opt s.base (by omega) (by omega)
    have two := opt (s.base+1) (by omega) (by omega)
    cases yes
    · simp only [b,Bool.false_eq_true,if_false] at one two ma mc
      refine ⟨⟨?_,fun bad => False.elim (bad two)⟩,⟨fun bad => False.elim (bad two),
        fun _ => ma.trans (ctx.roots _ ord.1.1).symm⟩,
        fun bad => False.elim (bad two),fun _ => mc.trans (ctx.roots _ ord.2.2.1.1).symm⟩
      simp [Cursor.alloc,holds_cons,holds_nil,E.eval,one,two]
    · have z : τ.ints (s.base+2) = d.arg := by
        simp only [request,fills_append,fills_cons] at slots
        exact slots.1.1.1.2.2.1.1
      obtain ⟨init,unpack⟩ := holds_append.mp (grant (s := s) ctx.input z one two)
      obtain ⟨ranges,after⟩ := reply_facts bound legal ord ok ctx (b := b) rfl slots resp put
      obtain ⟨wa,wc⟩ := pair_ok put
      have on : τ.options (s.base+1) ≠ none := by rw [two]; simp
      exact ⟨⟨(holds_append.mp init).1,fun _ => holds_append.mpr
        ⟨holds_append.mpr ⟨unpack,ranges⟩,after⟩⟩,
        ⟨fun _ => ma.trans wa.symm,fun off => False.elim (on off)⟩,
        fun _ => mc.trans wc.symm,fun off => False.elim (on off)⟩
  intro j lt
  simp only [Cursor.single,Cursor.step]
  split
  · subst j; exact ma
  split
  · subst j; exact mc
  rename_i l r
  cases yes <;> simpa [data,Forest.Call.changed,l,r] using ctx.roots j lt

end Makoto.S1.Blend.Actual
