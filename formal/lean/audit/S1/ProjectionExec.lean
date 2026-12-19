import ProjectionDecode
import ProjectionGoals
import ProjectedRanges
import Instructions

/-! Execution of the two decoded procedures in each table. Use the
checked instructions for bounds, ranges and stores. The caller always
restores through its own checked places, never a saved root value. -/
namespace Makoto.S1.Projection
open Loans

private def empty : Frame := fun _ => none

private def num (ty : Ty) (n : Nat) := Value.num ty n

private def lit (ty : Ty) (n : Nat) := Operand.const (num ty n)

private theorem fits8 {n : Nat} (h : n < 2^8) : Ty.u8.Fits n := by
  change (0 : Int) ≤ n ∧ (n : Int) ≤ 255
  omega

private theorem fits32 {n : Nat} (h : n < 2^32) : Ty.u32.Fits n := by
  change (0 : Int) ≤ n ∧ (n : Int) ≤ 4294967295
  omega

private theorem fits64 {n : Nat} (h : n < 2^64) : Ty.usize.Fits n := by
  change (0 : Int) ≤ n ∧ (n : Int) ≤ 18446744073709551615
  omega

private theorem constant (s : Frame) {ty : Ty} {n : Nat} (h : ty.Fits n) :
    operand s (lit ty n) = some (num ty n,s) := by
  simp [operand,lit,num,Value.num,Value.literal,h]

private theorem store {s t : Frame} {ty : Ty} {n : Nat} {p : Place}
    (loc : Makoto.S1.Site) (h : ty.Fits n) (ok : assign s p (num ty n) = some t) :
    execute loc s (.assign p (lit ty n)) = .ok t := by
  simp only [execute,constant s h,Bind.bind,Except.bind,need,ok]

private theorem arrayView {s : Frame} {i : Nat} {xs : List Value}
    (source : s i = some (.array xs)) (live : ∀ x ∈ xs, x.allowed .read = true) :
    readView s ⟨i,[]⟩ = some ⟨.array xs,some⟩ := by
  simp [readView,view,source,descend,Value.allowed,allowed_all_iff.mpr live]

private theorem bound {s : Frame} {i dst n : Nat} {xs : List Value}
    (loc : Makoto.S1.Site) (source : s i = some (.array xs))
    (live : ∀ x ∈ xs, x.allowed .read = true) (fit : Ty.usize.Fits n) (inside : n < xs.length) :
    execute loc s (.bounds dst (lit .usize n) ⟨i,[]⟩) =
      .ok (setSlot s dst (some (num .usize n))) := by
  simp only [execute,constant s fit,Bind.bind,Except.bind,need,num,Value.num,
    arrayView source live,Value.elems]
  rw [if_neg (by omega)]
  rfl

private theorem rangeStep {s : Frame} {l h u v : Nat} {xs : List Value}
    (loc : Makoto.S1.Site) (source : s 0 = some (.array xs))
    (live : ∀ x ∈ xs, x.allowed .read = true)
    (lf : Ty.usize.Fits l) (hf : Ty.usize.Fits h) (ord : l < h)
    (inside : h ≤ xs.length) (ne : u ≠ v) :
    execute loc s (.range ⟨0,[]⟩ (lit .usize l) (lit .usize h) u v) =
      .ok (setSlot (setSlot s u (some (num .usize l))) v (some (num .usize h))) := by
  simp only [execute,constant s lf,constant s hf,Bind.bind,Except.bind,need,num,Value.num,
    arrayView source live,Value.elems]
  rw [if_neg (by simp [ne]),if_neg (by omega)]
  rfl

def u32 (n : Nat) := Value.num .u32 n
def byte (n : Nat) := Value.num .u8 n

namespace Fields

def put (f : Fields) (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨5,0⟩ s (.assign ⟨0,[]⟩ (lit .u32 f.x))
  execute ⟨5,1⟩ t (.assign ⟨1,[]⟩ (lit .u32 f.y))

def loans := [field 0 0 0, field 0 1 1]

def fill (f : Fields) (s : Frame) : Except Fault Frame := do
  let input ← need ⟨6,0⟩ (snapshot s empty loans)
  let output ← f.put input
  need ⟨6,0⟩ (restore output loans s)

def Correct (f : Fields) : Prop :=
  (∀ s, ∃ out, f.put s = .ok out ∧ out 0 = some (u32 f.a) ∧ out 1 = some (u32 f.b) ∧
    ∀ k, 2 ≤ k → out k = s k) ∧
  ∀ s a b, a < 2^32 → b < 2^32 → s 0 = some (.record 0 [u32 a,u32 b]) →
    ∃ input output t,
      snapshot s empty loans = some input ∧ input 0 = some (u32 a) ∧ input 1 = some (u32 b) ∧
      f.put input = .ok output ∧ restore output loans s = some t ∧
      restore output loans.reverse s = some t ∧ f.fill s = .ok t ∧
      t 0 = some (.record 0 [u32 f.left,u32 f.right]) ∧ ∀ k, k ≠ 0 → t k = s k

theorem execute {f : Fields} (bounds : f.Bounded) (safe : f.Safe) : f.Correct := by
  have first : ∀ s, ∃ out, f.put s = .ok out ∧ out 0 = some (u32 f.a) ∧ out 1 = some (u32 f.b) ∧
      ∀ k, 2 ≤ k → out k = s k := by
    intro s
    let u := setSlot s 0 (some (u32 f.x))
    let t := setSlot u 1 (some (u32 f.y))
    have x := store (s := s) (t := u) (p := ⟨0,[]⟩) ⟨5,0⟩ (fits32 bounds.1) rfl
    have y := store (s := u) (t := t) (p := ⟨1,[]⟩) ⟨5,1⟩ (fits32 bounds.2.1) rfl
    refine ⟨t,?_,?_,?_,?_⟩
    · simp only [put,x,y,Bind.bind,Except.bind]
    · rw [← safe.1]; rfl
    · rw [← safe.2.1]; rfl
    · intro k hk
      simp [t,u,setSlot,show k ≠ 1 by omega,show k ≠ 0 by omega]
  refine ⟨first,?_⟩
  intro s a b _ _ src
  have snap := snapshot_pair (seed := empty) (i := 0) (j := 1) src rfl rfl (by decide)
  obtain ⟨out,done,x,y,_⟩ := first (setSlot (setSlot empty 1 (some (u32 b))) 0 (some (u32 a)))
  obtain ⟨lr,rl⟩ := restore_pair src x y
  refine ⟨_,out,_,snap,rfl,rfl,done,lr,rl,?_,?_,fun _ ne => slot_frame _ _ ne⟩
  · simp only [fill,loans,snap,need,Bind.bind,Except.bind,done,lr]
  · rw [← safe.2.2.1,← safe.2.2.2]; rfl

end Fields

namespace Ranges

def first (r : Ranges) : Loans.Range := ⟨1,2,r.lo₁,r.hi₁⟩
def second (r : Ranges) : Loans.Range := ⟨3,4,r.lo₂,r.hi₂⟩
def loans (r : Ranges) := [r.first.loan 0 0, r.second.loan 0 1]

def put (r : Ranges) (s : Frame) : Except Fault Frame := do
  let u ← execute ⟨5,0⟩ s (.bounds 2 (lit .usize r.i) ⟨0,[]⟩)
  let v ← execute ⟨5,1⟩ u (.assign ⟨0,[.index 2]⟩ (lit .u8 r.x))
  let w ← execute ⟨5,2⟩ v (.bounds 3 (lit .usize r.j) ⟨1,[]⟩)
  execute ⟨5,3⟩ w (.assign ⟨1,[.index 3]⟩ (lit .u8 r.y))

def windows (r : Ranges) (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨6,0⟩ s (.range ⟨0,[]⟩ (lit .usize r.lo₁) (lit .usize r.hi₁) 1 2)
  execute ⟨6,1⟩ t (.range ⟨0,[]⟩ (lit .usize r.lo₂) (lit .usize r.hi₂) 3 4)

def fill (r : Ranges) (s : Frame) : Except Fault Frame := do
  let caller ← r.windows s
  let input ← need ⟨6,2⟩ (snapshot caller empty r.loans)
  let output ← r.put input
  need ⟨6,2⟩ (restore output r.loans caller)

def Live (xs : List Value) := ∀ x ∈ xs, x.allowed .read = true

def PutOK (r : Ranges) : Prop :=
  ∀ s (xs ys : List Value), s 0 = some (.array xs) → s 1 = some (.array ys) →
    Live xs → Live ys → 0 < xs.length → 0 < ys.length →
    ∃ out, r.put s = .ok out ∧ out 0 = some (.array (xs.set 0 (byte r.x))) ∧
      out 1 = some (.array (ys.set 0 (byte r.y))) ∧ ∀ k, 4 ≤ k → out k = s k

private theorem indexRead {s : Frame} {k n : Nat}
    (v : s k = some (num .usize n)) (h : n < 2^64) : index s k = some n := by
  simp [index,v,num,Value.num,guard,fits64 h]

private theorem indexed {s : Frame} {k n : Nat} {xs : List Value} (loc : Makoto.S1.Site)
    (src : s k = some (.array xs)) (slot : index s (k+2) = some 0)
    (nonempty : 0 < xs.length) (small : n < 2^8) :
    execute loc s (.assign ⟨k,[.index (k+2)]⟩ (lit .u8 n)) =
      .ok (setSlot s k (some (.array (xs.set 0 (byte n))))) := by
  apply store loc (fits8 small)
  simp [assign,view,src,descend,slot,List.getElem?_eq_getElem nonempty,View.child,num,byte]

theorem put_ok {r : Ranges} (bounds : r.Bounded) (safe : r.Safe) : r.PutOK := by
  intro s xs ys a b lx ly nx ny
  obtain ⟨i,j,x,y,_⟩ := bounds
  let u := setSlot s 2 (some (num .usize r.i))
  let v := setSlot u 0 (some (.array (xs.set 0 (byte r.x))))
  let w := setSlot v 3 (some (num .usize r.j))
  let z := setSlot w 1 (some (.array (ys.set 0 (byte r.y))))
  have cu := bound (dst := 2) ⟨5,0⟩ a lx (fits64 i) (by rw [safe.1]; exact nx)
  have cv := indexed (s := u) (k := 0) ⟨5,1⟩ (by exact a)
    ((indexRead rfl i).trans (congrArg some safe.1)) nx x
  have cw := bound (s := v) (i := 1) (dst := 3) ⟨5,2⟩ (by exact b) ly (fits64 j)
    (by rw [safe.2.1]; exact ny)
  have cz := indexed (s := w) (k := 1) ⟨5,3⟩ (by exact b)
    ((indexRead rfl j).trans (congrArg some safe.2.1)) ny y
  refine ⟨z,?_,rfl,rfl,?_⟩
  · dsimp only [w,v,u] at cv cw cz
    simp only [put,cu,cv,cw,cz,Bind.bind,Except.bind]
    <;> rfl
  · intro k hk
    simp [z,w,v,u,setSlot,show k ≠ 3 by omega,show k ≠ 2 by omega,
      show k ≠ 1 by omega,show k ≠ 0 by omega]

def checkedFrame (r : Ranges) (s : Frame) :=
  setSlot (setSlot (setSlot (setSlot s 1 (some (num .usize r.lo₁)))
    2 (some (num .usize r.hi₁))) 3 (some (num .usize r.lo₂))) 4 (some (num .usize r.hi₂))

theorem windows_ok {r : Ranges} (bounds : r.Bounded) (safe : r.Safe)
    {s : Frame} {xs : List Value} (src : s 0 = some (.array xs)) (len : xs.length = r.n)
    (live : Live xs) :
    r.windows s = .ok (r.checkedFrame s) ∧
    r.first.Valid (r.checkedFrame s) 0 xs.length (r.first.slice xs) ∧
    r.second.Valid (r.checkedFrame s) 0 xs.length (r.second.slice xs) ∧
    apart (r.checkedFrame s) (r.first.loan 0 0) (r.second.loan 0 1) = true := by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩ := bounds
  obtain ⟨_,_,ab,bx,cd,dx,off,_⟩ := safe
  rw [← len] at bx dx
  let t := setSlot (setSlot s 1 (some (num .usize r.lo₁))) 2 (some (num .usize r.hi₁))
  have fst := rangeStep (u := 1) (v := 2) ⟨6,0⟩ src live (fits64 a) (fits64 b) ab bx (by decide)
  have snd := rangeStep (s := t) (u := 3) (v := 4) ⟨6,1⟩ (by exact src) live
    (fits64 c) (fits64 d) cd dx (by decide)
  have va : r.first.Valid (r.checkedFrame s) 0 xs.length (r.first.slice xs) :=
    ⟨by simp [first],by simp [first],indexRead rfl a,indexRead rfl b,Nat.le_of_lt ab,bx,
      Range.slice_length (a := r.first) (Nat.le_of_lt ab) bx⟩
  have vb : r.second.Valid (r.checkedFrame s) 0 xs.length (r.second.slice xs) :=
    ⟨by simp [second],by simp [second],indexRead rfl c,indexRead rfl d,Nat.le_of_lt cd,dx,
      Range.slice_length (a := r.second) (Nat.le_of_lt cd) dx⟩
  refine ⟨?_,va,vb,(Range.apart_iff va.left va.right vb.left vb.right).mpr ?_⟩
  · dsimp only [t] at snd
    simp only [windows,fst,snd,Bind.bind,Except.bind]
    <;> rfl
  · exact ⟨Or.inl (by simp [first,second]),Or.inr (Or.inr off)⟩

def result (r : Ranges) (xs : List Value) := (xs.set r.lo₁ (byte r.x)).set r.lo₂ (byte r.y)

def Correct (r : Ranges) : Prop :=
  r.PutOK ∧ ∀ s xs, s 0 = some (.array xs) → xs.length = r.n → Live xs →
    let caller := r.checkedFrame s
    let t := setSlot caller 0 (some (.array (r.result xs)))
    r.windows s = .ok caller ∧
    0 < (r.first.slice xs).length ∧ 0 < (r.second.slice xs).length ∧
    (∃ input output, snapshot caller empty r.loans = some input ∧
      input 0 = some (.array (r.first.slice xs)) ∧ input 1 = some (.array (r.second.slice xs)) ∧
      r.put input = .ok output ∧ restore output r.loans caller = some t ∧
      restore output r.loans.reverse caller = some t) ∧
    r.fill s = .ok t ∧ (r.result xs).length = xs.length ∧ (r.result xs).length = r.size ∧
    (r.result xs)[r.lo₁]? = some (byte r.x) ∧ (r.result xs)[r.lo₂]? = some (byte r.y) ∧
    (∀ k, k ≠ r.lo₁ → k ≠ r.lo₂ → (r.result xs)[k]? = xs[k]?) ∧
    (∀ k, k ≠ 0 → t k = caller k) ∧ ∀ k, 5 ≤ k → t k = s k

theorem execute {r : Ranges} (bounds : r.Bounded) (safe : r.Safe) : r.Correct := by
  have child := put_ok bounds safe
  refine ⟨child,?_⟩
  intro s xs src len live
  let caller := r.checkedFrame s
  have original : caller 0 = some (.array xs) := src
  obtain ⟨done,ha,hb,sep⟩ := windows_ok bounds safe src len live
  obtain ⟨_,_,ab,bx,cd,dx,off,size⟩ := safe
  have nx : 0 < (r.first.slice xs).length := by rw [ha.size]; exact Nat.sub_pos_of_lt ab
  have ny : 0 < (r.second.slice xs).length := by rw [hb.size]; exact Nat.sub_pos_of_lt cd
  let input := setSlot (setSlot empty 1 (some (.array (r.second.slice xs))))
    0 (some (.array (r.first.slice xs)))
  have snap : snapshot caller empty r.loans = some input :=
    snapshot_ranges original ha hb sep (by decide) live
  have ls (a : Loans.Range) : Live (a.slice xs) :=
    fun v h => live v (List.mem_of_mem_drop (List.mem_of_mem_take h))
  obtain ⟨output,run,firstOut,secondOut,_⟩ := child input _ _ rfl rfl (ls r.first) (ls r.second) nx ny
  obtain ⟨lr,rl⟩ := restore_firsts original ha hb ⟨ab,cd⟩ sep firstOut secondOut
  refine ⟨done,nx,ny,⟨input,output,snap,rfl,rfl,run,lr,rl⟩,?_,by simp [result],
    by simp [result,len,size],?_,?_,?_,fun _ ne => slot_frame _ _ ne,?_⟩
  · change restore output r.loans (r.checkedFrame s) =
      some (setSlot (r.checkedFrame s) 0 (some (.array (r.result xs)))) at lr
    dsimp only [caller] at snap
    simp only [fill,done,Bind.bind,Except.bind,need,snap,run,lr]
  · unfold result
    rw [List.getElem?_set_ne (by omega),List.getElem?_set_self (by omega)]
  · exact List.getElem?_set_self (by rw [List.length_set]; omega)
  · intro k left right
    unfold result
    rw [List.getElem?_set_ne right.symm,List.getElem?_set_ne left.symm]
  · intro k hk
    simp [checkedFrame,setSlot,show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega,
      show k ≠ 3 by omega,show k ≠ 4 by omega]

end Ranges

end Makoto.S1.Projection
