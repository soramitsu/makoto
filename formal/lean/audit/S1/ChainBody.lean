import ChainLocal

/-! The shared loan supplies the first write. The second write consumes
the box after checking its destination. The two results and the emptied
slot are established together for the same helper frame. -/
namespace Makoto.S1.Chain
open Loans

variable {s : Frame} {i j n : Nat} {xs ys zs : List Value} {v : Value} {x : Int}

private def mark (s : Frame) (n : Nat) := setSlot s n (some (.num .usize 0))

private theorem mark_index (s : Frame) (n : Nat) : index (mark s n) n = some 0 := by
  simp [index,mark,setSlot,Value.num,guard,show Ty.usize.Fits 0 by decide]

private theorem bounds (site : Nat) (slot : s i = some (.array xs))
    (live : allowedAll .read xs = true) (len : 0 < xs.length) :
    execute ⟨5,site⟩ s (.bounds n (.const (.num .usize 0)) ⟨i,[]⟩) = .ok (mark s n) := by
  have seen : readView s ⟨i,[]⟩ = some ⟨.array xs,some⟩ := by
    simp [readView,view,slot,descend,Value.allowed,live]
  have constant : operand s (.const (.num .usize 0)) = some (.num .usize 0,s) := rfl
  simp only [Value.num] at constant
  simp only [execute,constant,Bind.bind,Except.bind,need,seen,Value.num,Value.elems]
  rw [if_neg (by omega)]
  rfl

private theorem load (slot : s 1 = some (.array ys)) (idx : index s 5 = some 0)
    (hit : ys[0]? = some v) (copy : v.allowed .copy = true) :
    execute ⟨5,2⟩ s (.bind 6 (.load ⟨1,[.index 5]⟩)) = .ok (setSlot s 6 (some v)) := by
  simp [execute,eval,readView,view,slot,descend,idx,hit,View.child,copy,need,Bind.bind,Except.bind]
  <;> rfl

private theorem store (site : Nat) (slot : s i = some (.array xs))
    (idx : index s n = some 0) (len : 0 < xs.length) (value : s j = some v)
    (copy : v.allowed .copy = true) :
    execute ⟨5,site⟩ s (.assign ⟨i,[.index n]⟩ (.copy j)) =
      .ok (setSlot s i (some (.array (xs.set 0 v)))) := by
  have op : operand s (.copy j) = some (v,s) := by simp [operand,readSlot,value,copy,guard]
  have ok : assign s ⟨i,[.index n]⟩ v = some (setSlot s i (some (.array (xs.set 0 v)))) := by
    simp [assign,view,slot,descend,idx,List.getElem?_eq_getElem len,View.child]
  simp only [execute,op,need,Bind.bind,Except.bind,ok]

private theorem unpack (got : s 3 = some (.box (.num .u8 x))) :
    execute ⟨5,5⟩ s (.bind 8 (.unbox (.move 3))) =
      .ok (setSlot (setSlot s 3 none) 8 (some (.num .u8 x))) := by
  have step : operand s (.move 3) = some (.box (.num .u8 x),setSlot s 3 none) := by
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
  have h0 := bounds (n := 4) 0 a liveA lenA
  have h1 := bounds (s := p) (i := 1) (n := 5) 1 b liveB (List.getElem?_eq_some_iff.mp hit).choose
  have h2 := load (s := q) b (mark_index _ _) hit copy
  have idx : index t 4 = some 0 := index_preserved (by decide)
    (index_preserved (by decide) (mark_index s 4) _) _
  have h3 := store (s := t) (i := 0) (j := 6) 3 a idx lenA (if_pos rfl) copy
  have h4 := bounds (s := u) (i := 2) (n := 7) 4 c liveC lenC
  have h5 := unpack (s := r) box
  have idx' : index w 7 = some 0 := mark_index u 7
  have h6 := store (s := w) (i := 2) (j := 8) (v := .num .u8 x) 6 c idx' lenC (if_pos rfl) rfl
  refine ⟨setSlot w 2 (some (.array (zs.set 0 (.num .u8 x)))),?_,rfl,b,rfl,rfl⟩
  dsimp only [p,q,t,u,r,w] at h0 h1 h2 h3 h4 h5 h6 ⊢
  simp only [put,h0,h1,h2,h3,h4,h5,h6,Except.toOption,Bind.bind,Option.bind]

end Makoto.S1.Chain
