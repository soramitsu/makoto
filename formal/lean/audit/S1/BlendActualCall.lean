import BlendContext

/-! Probe each call on its success edge, even when this run declines
the allocation. Restore the actual returned slices into the two root
versions in declaration order. -/
namespace Makoto.S1.Blend.Actual
open Projection
open Forest (Cursor Roots size)
open Multi (Cell Fills fills_cons fills_append scalar)
open Cross (Facts Vars)

variable {q : Shape} {d : Input q} {s : Cursor} {g : Forest.Call} {a b : Roots}
  {lo hi k i u v r : Nat} {ρ : Env} {vs : Vars} {hs : Facts}

def request (d : Input q) (g : Forest.Call) (k : Nat) :=
  [scalar 0,scalar 0,({number := d.arg} : Cell)] ++ g.a.probe k ++ g.b.probe k ++ g.c.probe k

theorem grant (input : Fixed d ρ) (z : ρ.ints (s.base+2) = d.arg)
    (one : ρ.options s.base = some d.arg) (two : ρ.options (s.base+1) = some d.arg) :
    Holds ρ (s.grant q.sizes.length) := by
  have ok : Word 8 d.arg := d.small
  simp [Cursor.grant,Cursor.alloc,Cross.unpack,holds_cons,holds_nil,Cross.someTest,
    word_iff,E.eval,input.arg,z,one,two,ok]
  simpa [word,E.eval,Word] using ok

theorem Reach.call (pre : Reach d s i k a hs) (legal : Legal q.sizes a)
    (ord : g.Bounded q.sizes.length) (good : Valid (s.rows q.sizes.length i g vs hs)) :
    g.Fits q.sizes k := by
  obtain ⟨τ,⟨ctx,h⟩,lay,opt⟩ := pre (request d g k) (fun _ => some d.arg)
  simp only [Cursor.rows,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at good
  obtain ⟨⟨⟨first,second⟩,third⟩,na,nb,nc⟩ := good
  simp only [request,fills_append] at lay
  obtain ⟨⟨⟨initial,left⟩,mid⟩,right⟩ := lay
  have z := (fills_cons.mp (fills_cons.mp (fills_cons.mp initial).2).2).1.1
  have start := holds_append.mpr ⟨ctx,grant (s := s) h.input z (opt _ (by omega)) (opt _ (by omega))⟩
  have p := Forest.Arg.realize first start h.idx left
  have before := holds_append.mpr ⟨start,p⟩
  have m := Forest.Arg.realize second before h.idx mid
  have t := Forest.Arg.realize third (holds_append.mpr ⟨before,m⟩) h.idx right
  have all := holds_append.mpr ⟨start,holds_append.mpr ⟨holds_append.mpr ⟨p,m⟩,t⟩⟩
  have lens := h.roots.lengths legal
  exact ⟨Forest.Arg.necessary p h.idx (lens _ ord.1.1) (na τ all),
    Forest.Arg.necessary m h.idx (lens _ ord.2.1.1) (nb τ all),
    Forest.Arg.necessary t h.idx (lens _ ord.2.2.1.1) (nc τ all)⟩

theorem arg_ok {arg : Forest.Arg} (bound : q.Bounded) (root : arg.root < q.sizes.length)
    (ok : arg.Fits q.sizes k) (idx : ρ.ints i = ↑k)
    (len : (ρ.lists r).length = size q.sizes arg.root) (lay : Fills ρ u (arg.probe k)) :
    Holds ρ (arg.facts i r u) := by
  have := Forest.array_size_bound bound.1 root
  simp only [Forest.Arg.probe,fills_cons,Cell.read,scalar] at lay
  obtain ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩,⟨w,_⟩,_⟩ := lay
  rw [Forest.arg_iff,idx,x,y,show ρ.ints (u+2) = _ from z,show ρ.ints (u+3) = _ from w,len]
  unfold Word
  unfold Forest.Arg.Fits at ok
  omega

theorem splice_set (xs : List Int) (x : Int) (lt : lo < hi) :
    V2.list_splice xs lo hi (V2.list_slice (xs.set lo x) lo hi) = xs.set lo x := by
  let ys := xs.set lo x
  have front : ys.take lo = xs.take lo := by
    rw [show ys = _ from rfl,List.take_set,List.set_eq_of_length_le (by simp; omega)]
  have last : ys.drop hi = xs.drop hi := by simp [ys,List.drop_set,lt]
  simp only [V2.list_splice,V2.list_slice,Int.toNat_natCast,← Int.ofNat_sub (Nat.le_of_lt lt)]
  rw [← front,← last,List.append_assoc,← show (ys.drop lo).drop (hi-lo) = ys.drop hi by
    rw [List.drop_drop,Nat.add_sub_of_le (Nat.le_of_lt lt)]]
  rw [List.take_append_drop,List.take_append_drop]

def reply (b : Roots) (arg : Forest.Arg) (k : Nat) :=
  V2.list_slice (data b arg.root) (k+arg.lo : Nat) (k+arg.hi : Nat)

theorem reply_ok {arg : Forest.Arg} (bound : q.Bounded) (legal : Legal q.sizes b)
    (root : arg.root < q.sizes.length) (ok : arg.Fits q.sizes k) :
    Slice (reply b arg k) ∧ (reply b arg k).length = arg.hi-arg.lo := by
  obtain ⟨_,st⟩ := legal
  have := Forest.array_size_bound bound.1 root
  unfold Forest.Arg.Fits at ok
  have len : (reply b arg k).length = arg.hi-arg.lo := by
    simp [reply,data,V2.list_slice,st.len _ root]
    omega
  refine ⟨⟨by rw [len]; unfold Word; omega,?_⟩,len⟩
  simp only [reply,V2.list_slice,data,← List.map_drop,← List.map_take]
  exact bytes_ok fun v mem => st.typed _ root v (List.mem_of_mem_drop (List.mem_of_mem_take mem))

end Makoto.S1.Blend.Actual
