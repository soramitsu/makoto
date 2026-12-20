import NestRunSchedule
import GridRunGuard

/-! Both loads see the live root state before this attempt. The second
bounds check and load preserve the byte produced by the first. -/
namespace Makoto.S1.Nest
open Forest (Roots State Delta)
open Grid (Counters)

variable {q : Shape} {s : Frame} {a : Roots} {b : Load} {ns : List Nat}
  {last sum src dst : Nat}

theorem Load.read_ok (site : Nat) (base : State ns s a) (idx : Counters s src last sum)
    (far : ns.length ≤ src) (early : src+6 < dst) (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ord : b.Bounded ns.length) (fit : b.Fits ns last sum) :
    ∃ t, b.read site src dst s = some t ∧ State ns t a ∧
      t (dst+2) = some (.num .u8 (b.value last sum a)) ∧ Delta ns.length dst (dst+3) s t := by
  let i := b.index.atPoint last sum
  have inside : i < (a b.root).length := by rw [base.len _ ord.1]; exact fit
  have small : i < 2^64 := Nat.lt_trans fit (Forest.size_small tiny b.root)
  have hit := List.getElem?_eq_getElem inside
  obtain ⟨y,eq,_⟩ := base.typed _ ord.1 _ (List.getElem_mem inside)
  rw [eq] at hit
  have exactValue : b.value last sum a = y := by
    unfold value
    unfold i at hit
    rw [hit]
    rfl
  let t := setSlot s dst (some (.num .usize i))
  let u := setSlot t (dst+1) (some (.num .usize i))
  let v := setSlot u (dst+2) (some (.num .u8 y))
  have first := b.index.compute_ok site dst idx small
  have stored : State ns t a := base.slot _ (by omega)
  have fixed : State ns u a := stored.slot _ (by omega)
  have second := Grid.check_index (site+1) (d := dst) (i := i) (stored.root _ ord.1)
    (base.typed _ ord.1) (if_pos rfl) inside
  have valid : S1.index u (dst+1) = some i := by
    simp [S1.index,u,setSlot,Value.num,Forest.fits small,guard]
  have third := Grid.load_byte (site+2) (fixed.root _ ord.1) valid hit
  rw [exactValue]
  refine ⟨v,?_,fixed.slot _ (by omega),if_pos rfl,?_⟩
  · dsimp only [u,t,i] at second third
    simp only [read,first,second,third,Except.toOption,Bind.bind,Option.bind]
    rfl
  exact (Delta.slot s _ (by omega) (by omega)).trans
    ((Delta.slot t _ (by omega) (by omega)).trans (Delta.slot u _ (by omega) (by omega)))

private theorem compare (site : Nat) (gt : Bool) {y z : Int}
    (left : s (dst+2) = some (.num .u8 y)) (right : s (dst+5) = some (.num .u8 z)) :
    execute ⟨6,site⟩ s (.bind (dst+6) (.binary (if gt then .gt else .lt)
      (.copy (dst+2)) (.copy (dst+5)))) =
    .ok (setSlot s (dst+6) (some (.scalar (.flag (if gt then decide (y > z)
      else decide (y < z)))))) := by
  have l : operand s (.copy (dst+2)) = some (.num .u8 y,s) := by
    simp [operand,readSlot,left,Value.num,Value.allowed,guard]
  have r : operand s (.copy (dst+5)) = some (.num .u8 z,s) := by
    simp [operand,readSlot,right,Value.num,Value.allowed,guard]
  simp only [execute,eval,l,r,need,Bind.bind,Except.bind]
  cases gt <;> rfl

theorem pairCode_ok (site : Nat) {left right : Load} (gt : Bool)
    (base : State ns s a) (idx : Counters s src last sum)
    (far : ns.length ≤ src) (early : src+6 < dst) (tiny : ∀ z ∈ ns, z ≤ 65535)
    (ordL : left.Bounded ns.length) (ordR : right.Bounded ns.length)
    (fitL : left.Fits ns last sum) (fitR : right.Fits ns last sum) :
    ∃ t, pairCode left right gt site src dst s = some t ∧ State ns t a ∧
      t (dst+6) = some (.scalar (.flag (pairValue left right gt last sum a))) ∧
      Delta ns.length dst (dst+7) s t := by
  obtain ⟨t,readL,stored,l,d⟩ := Load.read_ok (dst := dst) site base idx far early tiny ordL fitL
  obtain ⟨u,readR,fixed,r,e⟩ := Load.read_ok (dst := dst+3) (site+3) stored
    (idx.keep d far early) far (by omega) tiny ordR fitR
  have cmp := compare (dst := dst) (site+6) gt ((e.off _ (by omega) (by omega)).trans l) r
  let v := setSlot u (dst+6) (some (.scalar (.flag (pairValue left right gt last sum a))))
  refine ⟨v,?_,fixed.slot _ (by omega),if_pos rfl,?_⟩
  · simp only [pairCode,readL,readR,cmp,Except.toOption,Bind.bind,Option.bind]
    rfl
  exact (d.widen (by omega) (by omega)).trans ((e.widen (by omega) (by omega)).trans
    (Delta.slot u _ (by omega) (by omega)))

end Makoto.S1.Nest
