import GridRunSchedule

/-! The guard reads the selected byte through the checked index in
the current root. Its value can depend on an earlier oracle response. -/
namespace Makoto.S1.Grid
open Forest (Roots State Delta Bytes)
open Loans

variable {q : Shape} {s : Frame} {a : Roots} {r n k d i limit : Nat}
  {xs : List Value} {y : Int}

theorem check_at (site dst : Nat) (slot : s r = some (.array xs)) (typed : Bytes xs)
    (read : s d = some (.num .usize i)) (inside : i < xs.length) :
    execute ⟨6,site⟩ s (.bounds dst (.copy d) ⟨r,[]⟩) =
      .ok (setSlot s dst (some (.num .usize i))) := by
  have seen : readView s ⟨r,[]⟩ = some ⟨.array xs,some⟩ := by
    simp [readView,view,slot,descend,Value.allowed,allowed_all_iff.mpr (typed.live .read)]
  simp only [execute,Forest.copied read,Bind.bind,Except.bind,need,seen,Value.num,Value.elems]
  rw [if_neg (by omega)]
  rfl

theorem check_index (site : Nat) (slot : s r = some (.array xs)) (typed : Bytes xs)
    (read : s d = some (.num .usize i)) (inside : i < xs.length) :
    execute ⟨6,site⟩ s (.bounds (d+1) (.copy d) ⟨r,[]⟩) =
      .ok (setSlot s (d+1) (some (.num .usize i))) :=
  check_at site _ slot typed read inside

theorem load_byte (site : Nat) (slot : s r = some (.array xs)) (idx : index s d = some i)
    (hit : xs[i]? = some (.num .u8 y)) :
    execute ⟨6,site⟩ s (.bind (d+1) (.load ⟨r,[.index d]⟩)) =
      .ok (setSlot s (d+1) (some (.num .u8 y))) := by
  simp [execute,eval,readView,view,slot,descend,idx,hit,View.child,Value.num,Value.allowed,
    need,Bind.bind,Except.bind]
  <;> rfl

private theorem compare_byte (read : s d = some (.num .u8 y)) (small : limit < 256) :
    execute ⟨6,13⟩ s (.bind (d+1) (.binary .lt (.copy d) (.const (.num .u8 limit)))) =
      .ok (setSlot s (d+1) (some (.scalar (.flag (decide (y < limit)))))) := by
  have valid : Ty.u8.Fits limit := by
    change (0 : Int) ≤ limit ∧ (limit : Int) ≤ 255
    omega
  have byte : operand s (.copy d) = some (.num .u8 y,s) := by
    simp [operand,readSlot,read,Value.num,Value.allowed,guard]
  have bound : operand s (.const (.num .u8 limit)) = some (.num .u8 limit,s) := by
    simp [operand,Value.num,Value.literal,valid]
  simp only [execute,eval,byte,bound,need,Bind.bind,Except.bind]
  rfl

theorem Shape.test_ok (bounded : q.Bounded) (fit : q.Fits n k)
    (base : State q.sizes s a) (idx : Counters s q.sizes.length n k) :
    ∃ t, q.test s = some (q.takeYes n k a,t) ∧ State q.sizes t a ∧
      Delta q.sizes.length (q.sizes.length+9) (q.sizes.length+13) s t := by
  obtain ⟨tiny,_,_,_,_,root,_,limit,_⟩ := bounded
  let r := q.sizes.length
  let i := q.index.atPoint n k
  have inside : i < (a q.root).length := by rw [base.len _ root]; exact fit.1
  have small : i < 2^64 := Nat.lt_trans fit.1 (Forest.size_small tiny q.root)
  have hit := List.getElem?_eq_getElem inside
  obtain ⟨y,eq,byte⟩ := base.typed _ root _ (List.getElem_mem inside)
  rw [eq] at hit
  let t := setSlot s (r+9) (some (.num .usize i))
  let u := setSlot t (r+10) (some (.num .usize i))
  let v := setSlot u (r+11) (some (.num .u8 y))
  let w := setSlot v (r+12) (some (.scalar (.flag (decide (y < q.threshold)))))
  have first := q.index.compute_ok 10 (r+9) idx small
  have stored : State q.sizes t a := base.slot _ (by omega)
  have fixed : State q.sizes u a := stored.slot _ (by omega)
  have second := check_index 11 (d := r+9) (i := i) (stored.root _ root) (base.typed _ root)
    (if_pos rfl) inside
  have valid : S1.index u (r+10) = some i := by
    simp [S1.index,u,setSlot,Value.num,Forest.fits small,guard]
  have third := load_byte 12 (fixed.root _ root) valid hit
  have last := compare_byte (s := v) (d := r+11) (y := y) (if_pos rfl) limit
  have flag := Forest.read_flag 14 (r+12) v (decide (y < q.threshold))
  refine ⟨w,?_,(fixed.slot _ (by omega)).slot _ (by omega),?_⟩
  · have choice : q.takeYes n k a = decide (y < q.threshold) := by
      unfold takeYes
      unfold i at hit
      rw [hit]
      have nonneg : 0 ≤ y := byte.1
      simp [Value.num,nonneg]
    rw [choice]
    dsimp only [v,u,t,i,r] at second third last flag first
    simp only [test,first,second,third,last,flag,Except.toOption,Bind.bind,Option.bind]
    rfl
  · exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
      ((Delta.slot u _ (by omega) (by omega)).trans (Delta.slot v _ (by omega) (by omega))))

end Makoto.S1.Grid
