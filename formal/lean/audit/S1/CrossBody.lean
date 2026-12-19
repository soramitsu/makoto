import CrossLocal

/-! The checked index slots determine both slices. The real mixed adapter
takes the exclusive and shared snapshots, runs the selected helper, and
writes back the first slice. The moved slot stays empty. -/
namespace Makoto.S1.Cross
open Loans

variable {q : Shape} {s entry out : Frame} {xs : List Value} {dst k : Nat} {x : Int}

def Shape.left (q : Shape) (dst k : Nat) : Range := ⟨dst+1,dst+2,k,k+q.first⟩
def Shape.right (q : Shape) (dst k : Nat) : Range := ⟨dst+4,dst+5,k+q.gap,q.hi⟩

structure Checked (q : Shape) (s : Frame) (dst k : Nat) : Prop where
  a : index s (dst+1) = some k
  b : index s (dst+2) = some (k+q.first)
  c : index s (dst+4) = some (k+q.gap)
  d : index s (dst+5) = some q.hi

private theorem loans (q : Shape) (dst k : Nat) :
    (q.arg dst).plan.loans =
      [Window.slice 0 0 (q.left dst k) true,Window.slice 0 1 (q.right dst k) false] := by
  cases h : q.boxed <;> simp only [Shape.arg,h] <;> rfl

private theorem vals (q : Shape) (dst : Nat) :
    (q.arg dst).plan.values = if q.boxed then [(2,.copy 2),(3,.move (dst-1))]
      else [(2,.copy 2)] := by
  cases h : q.boxed <;> simp only [Shape.arg,h] <;> rfl

private theorem saved (q : Shape) (s : Frame) (dst i : Nat) :
    Mixed.caller s (q.arg dst).plan i = if q.boxed = true ∧ dst-1 = i then none else s i := by
  cases h : q.boxed <;> simp [Mixed.caller,Mixed.Plan.moved,vals,h,Mixed.moving]

private theorem checked_saved (ok : Checked q s dst k) :
    Checked q (Mixed.caller s (q.arg dst).plan) dst k := by
  have fixed (j : Nat) (lt : dst < j) :
      index (Mixed.caller s (q.arg dst).plan) j = index s j := by
    simp [index,saved,show dst-1 ≠ j by omega]
  exact ⟨(fixed _ (by omega)).trans ok.a,(fixed _ (by omega)).trans ok.b,
    (fixed _ (by omega)).trans ok.c,(fixed _ (by omega)).trans ok.d⟩

private theorem wire (far : q.boxed = true → 4 < dst) : (q.arg dst).Wired := by
  have dst0 : (q.arg dst).plan.dst = none := rfl
  have given : (q.arg dst).plan.supplied = [] := rfl
  simp only [ArrayCall.Shape.Wired,Mixed.Plan.check,Mixed.Plan.formals,Mixed.Plan.moved,
    loans q dst 0,vals,dst0,given]
  cases h : q.boxed <;>
    simp [Mixed.independent,Mixed.isolated,Mixed.source,Mixed.moving,Mixed.away,Mixed.avoids,
      Window.slice,Shape.left,Shape.right,stable] <;> grind

private theorem checks (dst : Nat)
    (safe : q.source = .value 2 ∨ q.source = .get 1 0 ∨
      q.source = .take 3 ∨ q.source = .drop 2 3) : (q.arg dst).bodyChecks = true := by
  cases q
  dsimp only at safe
  rcases safe with rfl | rfl | rfl | rfl <;> rfl

theorem copy_x (slot : s 2 = some (.num .u8 x)) : operand s (.copy 2) = some (.num .u8 x,s) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,guard]

private theorem move_box (slot : s (dst-1) = some (.box (.num .u8 x))) :
    operand s (.move (dst-1)) = some (.box (.num .u8 x),setSlot s (dst-1) none) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,Value.mustCopy,guard]
  rfl

private theorem valid (ok : Checked q s dst k) (apart : q.first ≤ q.gap)
    (inside : k+q.gap < q.hi) (bound : q.hi ≤ xs.length) :
    ∀ g ∈ (q.arg dst).plan.loans, Window.Valid s 0 xs.length g := by
  rw [loans q dst k]
  intro g mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact .range 0 true (q.left dst k) ok.a ok.b (Nat.le_add_right _ _)
      (show k+q.first ≤ xs.length by omega)
  · exact .range 1 false (q.right dst k) ok.c ok.d (Nat.le_of_lt inside) bound

private theorem pairs_ok (ok : Checked q s dst k) (apart : q.first ≤ q.gap)
    (inside : k+q.gap < q.hi) (bound : q.hi ≤ xs.length) :
    pairs s (q.arg dst).plan.loans = true := by
  apply (Window.pairs_iff (valid ok apart inside bound)).mpr
  rw [loans q dst k]
  simp [Window.Independent,Window.covers,Window.slice,Shape.left,Shape.right,ok.a,ok.b,ok.c,ok.d]
  omega

private theorem values (slot : s 2 = some (.num .u8 x))
    (box : q.boxed = true → s (dst-1) = some (.box (.num .u8 x))) :
    ∀ b ∈ (q.arg dst).plan.values, ∃ v t, operand s b.2 = some (v,t) := by
  rw [vals]
  intro b mem
  split at mem
  · rename_i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_,_,copy_x slot⟩
    · exact ⟨_,_,move_box (box h)⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,_,copy_x slot⟩

private theorem entry_values (bound : Mixed.Bound s (q.arg dst).plan entry)
    (slot : s 2 = some (.num .u8 x))
    (box : q.boxed = true → s (dst-1) = some (.box (.num .u8 x))) :
    entry 2 = some (.num .u8 x) ∧
      (q.boxed = true → entry 3 = some (.box (.num .u8 x))) := by
  constructor
  · obtain ⟨v,t,run,seen⟩ := bound.values (2,.copy 2) (by rw [vals]; split <;> simp)
    change operand s (.copy 2) = _ at run
    rw [copy_x slot] at run
    cases run
    exact seen
  · intro h
    obtain ⟨v,t,run,seen⟩ := bound.values (3,.move (dst-1)) (by simp [vals,h])
    change operand s (.move (dst-1)) = _ at run
    rw [move_box (box h)] at run
    cases run
    exact seen

private theorem entry_slice {a : Range} {i : Nat} {ex : Bool} {p : Mixed.Plan}
    (bound : Mixed.Bound s p entry) (root : Mixed.caller s p 0 = some (.array xs))
    (live : ∀ v ∈ xs, v.allowed .read = true)
    (mem : Window.slice 0 i a ex ∈ p.loans)
    (left : index (Mixed.caller s p) a.start = some a.lo)
    (right : index (Mixed.caller s p) a.stop = some a.hi)
    (inside : a.lo < a.hi) (stop : a.hi ≤ xs.length) :
    entry i = some (.array (a.slice xs)) ∧ 0 < (a.slice xs).length := by
  have ready : allowedAll .read (a.slice xs) = true :=
    allowed_all_iff.mpr fun _ m => live _ (List.mem_of_mem_drop (List.mem_of_mem_take m))
  obtain ⟨v,read,seen⟩ := bound.loans _ mem
  rw [Window.read_slice root left right (Nat.le_of_lt inside) stop,if_pos ready] at read
  cases read
  exact ⟨seen,by rw [Range.slice_length (Nat.le_of_lt inside) stop]; omega⟩

private theorem selected (k : Nat) (inside : k+q.gap < q.hi) (bound : q.hi ≤ xs.length)
    (safe : q.source = .value 2 ∨ q.source = .get 1 0 ∨
      q.source = .take 3 ∨ q.source = .drop 2 3)
    (byte : entry 2 = some (.num .u8 x))
    (box : q.boxed = true → entry 3 = some (.box (.num .u8 x)))
    (right : entry 1 = some (.array ((q.right dst k).slice xs))) :
    (q.arg dst).selected entry = some (q.payload xs k x) := by
  rcases safe with h | h | h | h
  · simp [ArrayCall.Shape.selected,Shape.arg,Shape.payload,h,byte]
  · simp [ArrayCall.Shape.selected,Shape.arg,Shape.payload,h,right,Shape.right,Range.slice,
      List.getElem?_drop,show 0 < q.hi - (k+q.gap) by omega,
      List.getElem?_eq_getElem (show k+q.gap < xs.length by omega)]
  · have owned := box (by rw [Shape.boxed,h])
    simp [ArrayCall.Shape.selected,Shape.arg,Shape.payload,h,owned]
  · simp [ArrayCall.Shape.selected,Shape.arg,Shape.payload,h,byte]

private theorem restore_first {a b : Range} {v : Value}
    (root : s 0 = some (.array xs)) (left : index s a.start = some a.lo)
    (right : index s a.stop = some a.hi) (inside : a.lo < a.hi)
    (stop : a.hi ≤ xs.length) (result : out 0 = some (.array ((a.slice xs).set 0 v))) :
    restore out [Window.slice 0 0 a true,Window.slice 0 1 b false] s =
      some (setSlot s 0 (some (.array (xs.set a.lo v)))) := by
  have ok : a.Valid s 0 xs.length ((a.slice xs).set 0 v) :=
    ⟨index_ne_array root left,index_ne_array root right,left,right,Nat.le_of_lt inside,stop,
      by rw [List.length_set,Range.slice_length (Nat.le_of_lt inside) stop]⟩
  have eq : a.put xs ((a.slice xs).set 0 v) = xs.set a.lo v := by
    apply List.ext_getElem?
    intro i
    by_cases hit : a.contains i
    · rw [Range.inside ok hit]
      unfold Range.contains at hit
      by_cases same : i = a.lo
      · subst i
        simp [Range.slice_length ok.ordered stop,show 0 < a.hi-a.lo by omega,
          show a.lo < xs.length by omega]
      unfold Range.slice
      rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),
        List.getElem?_take,if_pos (by omega),List.getElem?_drop,Nat.add_sub_of_le hit.1]
    rw [Range.outside ok hit,List.getElem?_set_ne (by unfold Range.contains at hit; omega)]
  have done := Window.restore_slice (asSlice := true) root ok result
  rw [eq] at done
  exact restore_append [Window.slice 0 1 b false] done

private theorem returned {p : Mixed.Plan}
    (results : ∀ g ∈ p.loans, Window.Returned s out g) : Mixed.returned p out = true := by
  apply List.all_eq_true.mpr
  intro g mem
  by_cases ex : g.exclusive = true
  · obtain ⟨v,slot,live,_⟩ := results g mem ex
    simp [readSlot,guard,slot,live]
  · simp [ex]

theorem invoke_ok (ok : Checked q s dst k) (root : s 0 = some (.array xs))
    (slot : s 2 = some (.num .u8 x)) (far : q.boxed = true → 4 < dst)
    (box : q.boxed = true → s (dst-1) = some (.box (.num .u8 x)))
    (live : ∀ v ∈ xs, v.allowed .read = true) (copyable : ∀ v ∈ xs, v.allowed .copy = true)
    (first : 0 < q.first) (apart : q.first ≤ q.gap)
    (inside : k+q.gap < q.hi) (bound : q.hi ≤ xs.length) (pos : q.pos = 0)
    (safe : q.source = .value 2 ∨ q.source = .get 1 0 ∨
      q.source = .take 3 ∨ q.source = .drop 2 3) :
    ∃ t entry out, q.invoke dst s = some t ∧
      Mixed.prepare s (q.arg dst).plan = some (Mixed.caller s (q.arg dst).plan,entry) ∧
      (q.arg dst).body entry = some out ∧
      Mixed.finish (q.arg dst).plan (Mixed.caller s (q.arg dst).plan) out .unit = some t ∧
      t 0 = some (.array (xs.set k (q.payload xs k x))) ∧
      (∀ j, j ≠ 0 → (q.boxed = true → j ≠ dst-1) → t j = s j) ∧
      (q.boxed = true → entry 3 = some (.box (.num .u8 x)) ∧ out 3 = none ∧ t (dst-1) = none) := by
  have w := wire far
  have lo := checked_saved ok
  have source := (ArrayCall.Shape.root_unchanged (s := s) w).trans root
  have good := valid lo apart inside bound
  obtain ⟨entry,prep,bindings⟩ := ArrayCall.Shape.prepared w (values slot box)
    (pairs_ok lo apart inside bound) (fun g m => (good g m).ready source live)
  have a := entry_slice (a := q.left dst k) (i := 0) (ex := true) bindings source live
    (by rw [loans q dst k]; simp) lo.a lo.b (show k < k+q.first by omega)
    (show k+q.first ≤ xs.length by omega)
  have b := entry_slice (a := q.right dst k) (i := 1) (ex := false) bindings source live
    (by rw [loans q dst k]; simp) lo.c lo.d inside bound
  obtain ⟨byte,owned⟩ := entry_values bindings slot box
  have needs : ∀ i ∈ (q.arg dst).needs, ∃ ys, entry i = some (.array ys) ∧ 0 < ys.length := by
    intro i mem
    change i ∈ [0,1] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_,a⟩
    · exact ⟨_,b⟩
  have boxes : ∀ i j, (i,.move j) ∈ (q.arg dst).plan.values →
      ∃ z : Int, entry i = some (.box (.num .u8 z)) := by
    intro i j mem
    cases h : q.boxed <;> simp [vals,h] at mem
    exact ⟨x,mem.1.symm ▸ owned h⟩
  have tests := checks dst safe
  obtain ⟨out,run,eff,results⟩ := ArrayCall.Shape.body_ok w tests
    ⟨pos,List.mem_cons_self,by rcases safe with h | h | h | h <;> simp [Shape.arg,h]⟩
    bindings good source live copyable needs boxes
  obtain ⟨v,ys,chosen,_,input,_,output⟩ := eff.store
  rw [selected k inside bound safe byte owned b.1] at chosen
  cases chosen
  change entry 0 = some (.array ys) at input
  rw [a.1] at input
  cases input
  change out 0 = some (.array (((q.left dst k).slice xs).set q.pos (q.payload xs k x))) at output
  rw [pos] at output
  let t := setSlot (Mixed.caller s (q.arg dst).plan) 0 (some (.array (xs.set k (q.payload xs k x))))
  have restore_ok : restore out (q.arg dst).plan.loans (Mixed.caller s (q.arg dst).plan) = some t := by
    rw [loans q dst k]
    exact restore_first (a := q.left dst k) source lo.a lo.b
      (show k < k+q.first by omega) (show k+q.first ≤ xs.length by omega) output
  have finish : Mixed.finish (q.arg dst).plan (Mixed.caller s (q.arg dst).plan) out .unit = some t := by
    simp [Mixed.finish,returned results,guard,restore_ok,Mixed.result,w.1]
  refine ⟨t,entry,out,?_,prep,run,finish,if_pos rfl,?_,?_⟩
  · simp [Shape.invoke,prep,run,finish]
  · intro j nz away
    unfold t
    rw [slot_frame _ _ nz,saved,if_neg (fun h => away h.1 h.2.symm)]
  · intro h
    refine ⟨owned h,eff.all_moved tests (j := dst-1) (by simp [vals,h]),?_⟩
    have lt := far h
    simp [t,setSlot,saved,h,show dst-1 ≠ 0 by omega]

end Makoto.S1.Cross
