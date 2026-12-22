import DispatchRunSchedule
import GridRunGuard

/-! The guard consumes a checked index and an actual byte read. Its
four temporary slots are above all caller arguments and roots. -/
namespace Makoto.S1.Dispatch
open Forest (Roots State Delta)

variable {ns : List Nat} {s : Frame} {a : Roots} {src dst r o k limit d : Nat} {y : Int}

private theorem compare_byte (site : Nat) (read : s d = some (.num .u8 y)) (small : limit < 256) :
    execute ⟨6,site⟩ s (.bind (d+1) (.binary .lt (.copy d) (.const (.num .u8 limit)))) =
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

theorem test_ok (site : Nat) (tiny : ∀ n ∈ ns, n ≤ 65535)
    (root : r < ns.length) (threshold : limit < 256) (fit : k+o < Forest.size ns r)
    (base : State ns s a) (idx : s src = some (.num .usize k)) (low : ns.length ≤ dst) :
    ∃ t, test r o limit src dst site s = some (takeYes r o limit k a,t) ∧
      State ns t a ∧ Delta ns.length dst (dst+4) s t := by
  let i := k+o
  have inside : i < (a r).length := by rw [base.len _ root]; exact fit
  have small : i < 2^64 := Nat.lt_trans fit (Forest.size_small tiny r)
  have hit := List.getElem?_eq_getElem inside
  obtain ⟨y,eq,_⟩ := base.typed _ root _ (List.getElem_mem inside)
  rw [eq] at hit
  let t := setSlot s dst (some (.num .usize i))
  let u := setSlot t (dst+1) (some (.num .usize i))
  let v := setSlot u (dst+2) (some (.num .u8 y))
  let w := setSlot v (dst+3) (some (.scalar (.flag (decide (y < limit)))))
  have first := Forest.compute (dst := dst) (d := o) ⟨6,site⟩ idx small
  have stored : State ns t a := base.slot _ low
  have fixed : State ns u a := stored.slot _ (by omega)
  have second := Grid.check_index (site+1) (d := dst) (i := i) (stored.root _ root)
    (base.typed _ root) (if_pos rfl) inside
  have valid : S1.index u (dst+1) = some i := by
    simp [S1.index,u,setSlot,Value.num,Forest.fits small,guard]
  have third := Grid.load_byte (site+2) (fixed.root _ root) valid hit
  have last := compare_byte (site+3) (s := v) (d := dst+2) (y := y) (if_pos rfl) threshold
  have flag := Forest.read_flag (site+4) (dst+3) v (decide (y < limit))
  refine ⟨w,?_,(fixed.slot _ (by omega)).slot _ (by omega),?_⟩
  · have choice : takeYes r o limit k a = decide (y < limit) := by
      unfold takeYes
      unfold i at hit
      rw [hit]
      rfl
    rw [choice]
    dsimp only [v,u,t,i] at second third last flag
    simp only [test,first,second,third,last,flag,Except.toOption,Bind.bind,Option.bind]
    rfl
  · exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
      ((Delta.slot u _ (by omega) (by omega)).trans (Delta.slot v _ (by omega) (by omega))))

end Makoto.S1.Dispatch
