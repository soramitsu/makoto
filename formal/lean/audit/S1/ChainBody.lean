import ChainLocal

/-! The shared loan supplies the first write. The second write consumes
the box after checking its destination. The two results and the emptied
slot are established together for the same helper frame. -/
namespace Makoto.S1.Chain
open Loans

variable {s : Frame} {i j n : Nat} {xs ys zs : List Value} {v : Value} {x : Int}

def mark (s : Frame) (n : Nat) := setSlot s n (some (.num .usize 0))

theorem mark_index (s : Frame) (n : Nat) : index (mark s n) n = some 0 := by
  simp [index,mark,setSlot,Value.num,guard,show Ty.usize.Fits 0 by decide]

theorem bounds_zero (site : Nat) (slot : s i = some (.array xs))
    (live : allowedAll .read xs = true) (len : 0 < xs.length) :
    execute ⟨5,site⟩ s (.bounds n (.const (.num .usize 0)) ⟨i,[]⟩) = .ok (mark s n) := by
  have seen : readView s ⟨i,[]⟩ = some ⟨.array xs,some⟩ := by
    simp [readView,view,slot,descend,Value.allowed,live]
  have constant : operand s (.const (.num .usize 0)) = some (.num .usize 0,s) := rfl
  simp only [Value.num] at constant
  simp only [execute,constant,Bind.bind,Except.bind,need,seen,Value.num,Value.elems]
  rw [if_neg (by omega)]
  rfl

theorem load_zero {src a dst : Nat} (site : Nat)
    (slot : s src = some (.array ys)) (idx : index s a = some 0)
    (hit : ys[0]? = some v) (copy : v.allowed .copy = true) :
    execute ⟨5,site⟩ s (.bind dst (.load ⟨src,[.index a]⟩)) = .ok (setSlot s dst (some v)) := by
  simp [execute,eval,readView,view,slot,descend,idx,hit,View.child,copy,need,Bind.bind,Except.bind]
  <;> rfl

theorem store (site : Nat) (slot : s i = some (.array xs))
    (idx : index s n = some 0) (len : 0 < xs.length) (value : s j = some v)
    (copy : v.allowed .copy = true) :
    execute ⟨5,site⟩ s (.assign ⟨i,[.index n]⟩ (.copy j)) =
      .ok (setSlot s i (some (.array (xs.set 0 v)))) := by
  have op : operand s (.copy j) = some (v,s) := by simp [operand,readSlot,value,copy,guard]
  have ok : assign s ⟨i,[.index n]⟩ v = some (setSlot s i (some (.array (xs.set 0 v)))) := by
    simp [assign,view,slot,descend,idx,List.getElem?_eq_getElem len,View.child]
  simp only [execute,op,need,Bind.bind,Except.bind,ok]

theorem unpack {src dst : Nat} (site : Nat) (got : s src = some (.box (.num .u8 x))) :
    execute ⟨5,site⟩ s (.bind dst (.unbox (.move src))) =
      .ok (setSlot (setSlot s src none) dst (some (.num .u8 x))) := by
  have step : operand s (.move src) = some (.box (.num .u8 x),setSlot s src none) := by
    simp [operand,readSlot,got,Value.allowed,Value.num,Value.mustCopy,guard]
    rfl
  simp only [execute,eval,step,Bind.bind,Except.bind,need]
  rfl

theorem put_ok (a : s 0 = some (.array xs)) (b : s 1 = some (.array ys))
    (c : s 2 = some (.array zs)) (box : s 3 = some (.box (.num .u8 x)))
    (liveA : allowedAll .read xs = true) (liveB : allowedAll .read ys = true)
    (liveC : allowedAll .read zs = true) (lenA : 0 < xs.length) (lenC : 0 < zs.length)
    (hit : ys[0]? = some v) (copy : v.allowed .copy = true) :
    ∃ out, put s = some out ∧ out 0 = some (.array (xs.set 0 v)) ∧
      out 1 = some (.array ys) ∧ out 2 = some (.array (zs.set 0 (.num .u8 x))) ∧
      out 3 = none := by
  let p := mark s 4
  let q := mark p 5
  let t := setSlot q 6 (some v)
  let u := setSlot t 0 (some (.array (xs.set 0 v)))
  let r := mark u 7
  let w := setSlot (setSlot r 3 none) 8 (some (.num .u8 x))
  have h0 := bounds_zero (n := 4) 0 a liveA lenA
  have h1 := bounds_zero (s := p) (i := 1) (n := 5) 1 b liveB (List.getElem?_eq_some_iff.mp hit).choose
  have h2 := load_zero (src := 1) (dst := 6) (a := 5) (s := q) 2 b (mark_index _ _) hit copy
  have idx : index t 4 = some 0 := index_preserved (by decide)
    (index_preserved (by decide) (mark_index s 4) _) _
  have h3 := store (s := t) (i := 0) (j := 6) 3 a idx lenA (if_pos rfl) copy
  have h4 := bounds_zero (s := u) (i := 2) (n := 7) 4 c liveC lenC
  have h5 := unpack (src := 3) (dst := 8) (s := r) 5 box
  have idx' : index w 7 = some 0 := mark_index u 7
  have h6 := store (s := w) (i := 2) (j := 8) (v := .num .u8 x) 6 c idx' lenC (if_pos rfl) rfl
  refine ⟨setSlot w 2 (some (.array (zs.set 0 (.num .u8 x)))),?_,rfl,b,rfl,rfl⟩
  dsimp only [p,q,t,u,r,w] at h0 h1 h2 h3 h4 h5 h6 ⊢
  simp only [put,h0,h1,h2,h3,h4,h5,h6,Except.toOption,Bind.bind,Option.bind]

end Makoto.S1.Chain
