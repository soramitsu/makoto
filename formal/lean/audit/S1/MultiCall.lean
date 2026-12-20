import MultiSyntax
import MixedAdapter
import DynamicPairs
import Instructions

/-! Execute the checked indices, mixed snapshot, both helper assignments
and restoration at a single call site. The two arrays need not have the
same length. Their selected positions may have the same numeric index. -/
namespace Makoto.S1.Multi
open Loans

abbrev Roots := List Value × List Value

structure Cells (n : Nat) (xs : List Value) : Prop where
  size : xs.length = n
  live : ∀ a ∈ xs, a.allowed .read = true
  copy : ∀ a ∈ xs, a.allowed .copy = true

def changed (rev : Bool) (fixed : Option Nat) (k : Nat) (x : Int) (a : Roots) : Roots :=
  if rev then (a.1.set k (.num .u8 x), a.2.set (fixed.getD k) (a.1[k]?.getD .unit))
  else (a.1.set (fixed.getD k) (a.2[k]?.getD .unit), a.2.set k (.num .u8 x))

def firstIndex (fixed : Option Nat) (src : Nat) : Operand :=
  match fixed with
  | some j => .const (.num .usize j)
  | none => .copy src

def put (s : Frame) : Except Fault Frame := do
  let t ← execute ⟨5,0⟩ s (.assign ⟨0,[]⟩ (.copy 1))
  execute ⟨5,1⟩ t (.assign ⟨1,[]⟩ (.copy 2))

def step (rev : Bool) (fixed : Option Nat) (site src dst : Nat) (s : Frame) : Option Frame := do
  let t ← (execute ⟨6,site⟩ s
    (.bounds dst (firstIndex fixed src) ⟨if rev then 1 else 0,[]⟩)).toOption
  let u ← (execute ⟨6,site+1⟩ t
    (.bounds (dst+1) (.copy src) ⟨if rev then 0 else 1,[]⟩)).toOption
  let (saved,input) ← Mixed.prepare u (putPlan rev dst)
  let out ← (put input).toOption
  Mixed.finish (putPlan rev dst) saved out .unit

variable {s out : Frame} {xs ys : List Value} {site src dst k n m : Nat}
    {rev : Bool} {fixed : Option Nat} {x : Int}

private theorem allowed_set {mode : Access} {v : Value} (ok : v.allowed mode = true)
    (before : ∀ a ∈ xs, a.allowed mode = true) :
    ∀ a ∈ xs.set k v, a.allowed mode = true := by
  intro a mem
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  by_cases eq : k = i
  · subst i
    have inside := (List.getElem?_eq_some_iff.mp hi).choose
    rw [List.length_set] at inside
    rw [List.getElem?_set_self inside] at hi
    cases hi
    exact ok
  rw [List.getElem?_set_ne eq] at hi
  exact before _ (List.mem_of_getElem? hi)

private theorem Cells.set (c : Cells n xs) {v : Value} (live : v.allowed .read = true)
    (copy : v.allowed .copy = true) : Cells n (xs.set k v) :=
  ⟨List.length_set.trans c.size,allowed_set live c.live,allowed_set copy c.copy⟩

private theorem Cells.transfer (a : Cells n xs) (b : Cells m ys) {i : Nat} :
    Cells n (xs.set i (ys[k]?.getD .unit)) := by
  cases h : ys[k]? with
  | none => exact a.set rfl rfl
  | some v => exact a.set (b.live v (List.mem_of_getElem? h)) (b.copy v (List.mem_of_getElem? h))

theorem changed_cells (a : Cells n xs) (b : Cells m ys) :
    Cells n (changed rev fixed k x (xs,ys)).1 ∧ Cells m (changed rev fixed k x (xs,ys)).2 := by
  cases rev
  · exact ⟨a.transfer b,b.set rfl rfl⟩
  · exact ⟨a.set rfl rfl,b.transfer a⟩

private def lhs (rev : Bool) := if rev then 1 else 0
private def rhs (rev : Bool) := if rev then 0 else 1

private theorem apart_roots (rev : Bool) : lhs rev ≠ rhs rev := by cases rev <;> decide
private theorem lhs_lo (rev : Bool) : lhs rev ≤ 1 := by cases rev <;> decide
private theorem rhs_lo (rev : Bool) : rhs rev ≤ 1 := by cases rev <;> decide

private def entry (u v : Value) (x : Int) : Frame :=
  setSlot (setSlot (setSlot (fun _ => none) 2 (some (.num .u8 x))) 1 (some v)) 0 (some u)

private theorem copied {v : Value} (atSlot : s src = some v) (ok : v.allowed .copy = true) :
    operand s (.copy src) = some (v,s) := by
  simp [operand,readSlot,atSlot,ok,guard]

private theorem put_ok {u v : Value} (ok : v.allowed .copy = true) :
    put (entry u v x) = .ok (setSlot (setSlot (entry u v x) 0 (some v)) 1 (some (.num .u8 x))) := by
  let t := setSlot (entry u v x) 0 (some v)
  have first : execute ⟨5,0⟩ (entry u v x) (.assign ⟨0,[]⟩ (.copy 1)) = .ok t := by
    have read := copied (s := entry u v x) (src := 1) rfl ok
    simp only [execute,read,need,Bind.bind,Except.bind]
    rfl
  have arg := copied (s := t) (src := 2) (v := .num .u8 x) rfl rfl
  simp only [put,first,Bind.bind,Except.bind]
  simp only [execute,arg,need,Bind.bind,Except.bind]
  rfl

variable {i : Nat}

private theorem prepare_ok (a : Cells n xs) (b : Cells m ys)
    (p : s (lhs rev) = some (.array xs)) (q : s (rhs rev) = some (.array ys))
    (first : index s dst = some i) (second : index s (dst+1) = some k)
    (inside : i < xs.length) (other : k < ys.length) (byte : s 3 = some (.num .u8 x)) :
    Mixed.prepare s (putPlan rev dst) = some (s,entry xs[i] ys[k] x) := by
  have check : (putPlan rev dst).check s = true := by cases rev <;> rfl
  let seed := setSlot (fun _ => none) 2 (some (.num .u8 x))
  have staged : Mixed.stage s (putPlan rev dst).values (Mixed.install (putPlan rev dst).supplied) =
      some (s,seed) := by
    simp [putPlan,Mixed.stage,copied byte rfl,Mixed.install,seed]
  have firstRead := read_element (i := 0) p first
    (List.getElem?_eq_getElem inside) (a.live _ (List.getElem_mem inside))
  have secondRead := read_element (i := 1) q second
    (List.getElem?_eq_getElem other) (b.live _ (List.getElem_mem other))
  have saved : snapshot s seed (putPlan rev dst).loans = some (entry xs[i] ys[k] x) := by
    refine snapshot_two (l := element (lhs rev) 0 dst) (r := element (rhs rev) 1 (dst+1))
      (by decide : (0 : Nat) ≠ 1) ?_ ?_ firstRead secondRead
    · simp [apart,element,projected,apart_roots]
    · simp [stable,element,projected,index_ne_array p first,index_ne_array q first,
        index_ne_array p second,index_ne_array q second]
  simp [Mixed.prepare,check,staged,saved,guard]

private theorem restore_ordered {r t f g u v : Nat} {a b : Value}
    (distinct : r ≠ t) (p : s r = some (.array xs)) (q : s t = some (.array ys))
    (first : index s u = some i) (second : index s v = some k)
    (inside : i < xs.length) (other : k < ys.length)
    (retA : out f = some a) (retB : out g = some b) :
    restore out [element r f u,element t g v] s =
      some (setSlot (setSlot s r (some (.array (xs.set i a)))) t (some (.array (ys.set k b)))) := by
  have firstBack := restore_element p first inside retA
  exact (restore_append [element t g v] firstBack).trans
    (restore_element ((slot_frame s _ distinct.symm).trans q)
      (index_preserved (index_ne_array p second) second _) other retB)

-- Reversing the two write-backs preserves the entire caller frame, even
-- when the two projections use equal positions or the same index slot.
theorem restore_commutes {r t f g u v : Nat} {a b : Value}
    (distinct : r ≠ t) (p : s r = some (.array xs)) (q : s t = some (.array ys))
    (first : index s u = some i) (second : index s v = some k)
    (inside : i < xs.length) (other : k < ys.length)
    (retA : out f = some a) (retB : out g = some b) :
    restore out [element r f u,element t g v] s =
      restore out [element t g v,element r f u] s := by
  rw [restore_ordered distinct p q first second inside other retA retB,
      restore_ordered distinct.symm q p second first other inside retB retA]
  congr 1
  funext j
  by_cases eq : j = r
  · subst j
    simp [setSlot,distinct]
  simp [setSlot,eq]

private theorem finish_ok {a b : Value}
    (p : s (lhs rev) = some (.array xs)) (q : s (rhs rev) = some (.array ys))
    (first : index s dst = some i) (second : index s (dst+1) = some k)
    (inside : i < xs.length) (other : k < ys.length)
    (retA : out 0 = some a) (retB : out 1 = some b)
    (liveA : a.allowed .read = true) (liveB : b.allowed .read = true) :
    Mixed.finish (putPlan rev dst) s out .unit =
      some (setSlot (setSlot s (lhs rev) (some (.array (xs.set i a))))
        (rhs rev) (some (.array (ys.set k b)))) := by
  have available : Mixed.returned (putPlan rev dst) out = true := by
    simp [Mixed.returned,putPlan,readSlot,retA,retB,liveA,liveB,guard]
  have back : restore out (putPlan rev dst).loans s =
      some (setSlot (setSlot s (lhs rev) (some (.array (xs.set i a))))
        (rhs rev) (some (.array (ys.set k b)))) :=
    restore_ordered (apart_roots rev) p q first second inside other retA retB
  simp only [Mixed.finish,available,back]
  rfl

private theorem fits (small : k < 2^64) : Ty.usize.Fits k := by
  change (0 : Int) ≤ k ∧ (k : Int) ≤ 18446744073709551615
  omega

private theorem index_ok (slot : s src = some (.num .usize k)) (small : k < 2^64) :
    index s src = some k := by
  simp [index,slot,Value.num,guard,fits small]

private theorem first_ok (slot : s src = some (.num .usize k))
    (small : k < 2^64) (bound : fixed.getD 0 < 2^64) :
    operand s (firstIndex fixed src) = some (.num .usize (fixed.getD k),s) ∧
    fixed.getD k < 2^64 := by
  cases fixed with
  | none => exact ⟨copied slot rfl,small⟩
  | some j =>
    have ok : j < 2^64 := bound
    exact ⟨by simp [firstIndex,operand,Value.num,Value.literal,fits ok],ok⟩

private theorem bounds_ok {r : Nat} {o : Operand} (loc : Makoto.S1.Site)
    (source : s r = some (.array xs)) (live : ∀ v ∈ xs, v.allowed .read = true)
    (idx : operand s o = some (.num .usize k,s)) :
    execute loc s (.bounds dst o ⟨r,[]⟩) =
      if k < xs.length then .ok (setSlot s dst (some (.num .usize k)))
      else .error (loc.fault "bounds") := by
  have rd : readView s ⟨r,[]⟩ = some ⟨.array xs,some⟩ := by
    simp [readView,view,source,descend,Value.allowed,allowed_all_iff.mpr live]
  simp only [execute,idx,Bind.bind,Except.bind,need,Value.num,rd,Value.elems]
  split <;> split <;> first | rfl | omega

private theorem step_ordered (a : Cells n xs) (b : Cells m ys)
    (p : s (lhs rev) = some (.array xs)) (q : s (rhs rev) = some (.array ys))
    (idx : s src = some (.num .usize k)) (byte : s 3 = some (.num .u8 x))
    (lo : 3 < dst) (early : src < dst) (small : k < 2^64)
    (bound : fixed.getD 0 < 2^64) (fit : fixed.getD k < n) (other : k < m) :
    ∃ t, step rev fixed site src dst s = some t ∧
      t (lhs rev) = some (.array (xs.set (fixed.getD k) (ys[k]?.getD .unit))) ∧
      t (rhs rev) = some (.array (ys.set k (.num .u8 x))) ∧
      ∀ j, 1 < j → (j < dst ∨ dst+2 ≤ j) → t j = s j := by
  have left := lhs_lo rev
  have right := rhs_lo rev
  let i := fixed.getD k
  have hi : i < xs.length := a.size.symm ▸ fit
  have hk : k < ys.length := b.size.symm ▸ other
  obtain ⟨first,smallI⟩ := first_ok idx small bound
  let u := setSlot s dst (some (.num .usize i))
  let v := setSlot u (dst+1) (some (.num .usize k))
  have one := bounds_ok (dst := dst) ⟨6,site⟩ p a.live first
  have two := bounds_ok (dst := dst+1) ⟨6,site+1⟩
    (show u (rhs rev) = some (.array ys) from (slot_frame s _ (by omega)).trans q) b.live
    (copied (show u src = some (.num .usize k) from (slot_frame s _ (by omega)).trans idx) rfl)
  rw [if_pos hi] at one
  rw [if_pos hk] at two
  have keep (j : Nat) (off : j < dst ∨ dst+2 ≤ j) : v j = s j :=
    (slot_frame u _ (by omega)).trans (slot_frame s _ (by omega))
  have point : index v dst = some i :=
    index_ok (by simp [v,u,setSlot]) smallI
  have next : index v (dst+1) = some k := index_ok (if_pos rfl) small
  have av := (keep (lhs rev) (by omega)).trans p
  have bv := (keep (rhs rev) (by omega)).trans q
  have saved := prepare_ok a b av bv point next hi hk ((keep 3 (by omega)).trans byte)
  let input := entry xs[i] ys[k] x
  let out := setSlot (setSlot input 0 (some ys[k])) 1 (some (.num .u8 x))
  have ran := put_ok (u := xs[i]) (x := x) (b.copy _ (List.getElem_mem hk))
  have back := finish_ok (out := out) (a := ys[k]) (b := .num .u8 x)
    av bv point next hi hk rfl rfl (b.live _ (List.getElem_mem hk)) rfl
  refine ⟨setSlot (setSlot v (lhs rev) (some (.array (xs.set i ys[k]))))
    (rhs rev) (some (.array (ys.set k (.num .u8 x)))), ?_, ?_, if_pos rfl, ?_⟩
  · unfold lhs at one
    unfold rhs at two
    simp only [step,Bind.bind,Option.bind_eq_some_iff]
    exact ⟨u,congrArg Except.toOption one,v,congrArg Except.toOption two,(v,input),saved,
      out,congrArg Except.toOption ran,back⟩
  · simp [setSlot,apart_roots,List.getElem?_eq_getElem hk,i]
  intro j low off
  exact (slot_frame _ _ (by omega)).trans ((slot_frame _ _ (by omega)).trans (keep j off))

theorem step_ok (a : Cells n xs) (b : Cells m ys)
    (p : s 0 = some (.array xs)) (q : s 1 = some (.array ys))
    (i : s src = some (.num .usize k)) (byte : s 3 = some (.num .u8 x))
    (lo : 3 < dst) (_srcLo : 1 < src) (srcHi : src < dst) (small : k < 2^64)
    (bound : fixed.getD 0 < 2^64) (kp : k < n) (kq : k < m)
    (fit : fixed.getD k < if rev then m else n) :
    ∃ t, step rev fixed site src dst s = some t ∧
      t 0 = some (.array (changed rev fixed k x (xs,ys)).1) ∧
      t 1 = some (.array (changed rev fixed k x (xs,ys)).2) ∧
      ∀ j, 1 < j → (j < dst ∨ dst+2 ≤ j) → t j = s j := by
  cases rev
  · exact step_ordered (rev := false) a b p q i byte lo srcHi small bound fit kq
  · obtain ⟨t,ran,one,zero,kept⟩ := step_ordered (rev := true) (site := site)
      b a q p i byte lo srcHi small bound fit kp
    exact ⟨t,ran,zero,one,kept⟩

private theorem step_ordered_iff (a : Cells n xs) (b : Cells m ys)
    (p : s (lhs rev) = some (.array xs)) (q : s (rhs rev) = some (.array ys))
    (idx : s src = some (.num .usize k)) (byte : s 3 = some (.num .u8 x))
    (lo : 3 < dst) (early : src < dst) (small : k < 2^64)
    (bound : fixed.getD 0 < 2^64) :
    (∃ t, step rev fixed site src dst s = some t) ↔ fixed.getD k < n ∧ k < m := by
  constructor
  · rintro ⟨t,ran⟩
    let u := setSlot s dst (some (.num .usize (fixed.getD k)))
    have right := rhs_lo rev
    have one := bounds_ok (dst := dst) ⟨6,site⟩ p a.live (first_ok idx small bound).1
    have two := bounds_ok (dst := dst+1) ⟨6,site+1⟩
      (show u (rhs rev) = some (.array ys) from (slot_frame s _ (by omega)).trans q) b.live
      (copied (show u src = some (.num .usize k) from (slot_frame s _ (by omega)).trans idx) rfl)
    unfold lhs at one
    unfold rhs at two
    rw [a.size] at one
    rw [b.size] at two
    simp only [step,Bind.bind,Option.bind_eq_some_iff] at ran
    obtain ⟨w,hw,v,hv,_⟩ := ran
    rw [one] at hw
    split at hw
    · rename_i hi
      have eq : u = w := Option.some.inj hw
      rw [← eq,two] at hv
      split at hv
      · exact ⟨hi,by assumption⟩
      · contradiction
    · contradiction
  · rintro ⟨hi,hk⟩
    obtain ⟨t,ran,_⟩ := step_ordered (site := site) a b p q idx byte lo early small bound hi hk
    exact ⟨t,ran⟩

-- Only the positions the helper actually borrows must be in bounds.
theorem step_iff (a : Cells n xs) (b : Cells m ys)
    (p : s 0 = some (.array xs)) (q : s 1 = some (.array ys))
    (idx : s src = some (.num .usize k)) (byte : s 3 = some (.num .u8 x))
    (lo : 3 < dst) (early : src < dst) (small : k < 2^64)
    (bound : fixed.getD 0 < 2^64) :
    (∃ t, step rev fixed site src dst s = some t) ↔
      fixed.getD k < (if rev then m else n) ∧ k < (if rev then n else m) := by
  cases rev
  · exact step_ordered_iff (rev := false) a b p q idx byte lo early small bound
  · exact step_ordered_iff (rev := true) b a q p idx byte lo early small bound

end Makoto.S1.Multi
