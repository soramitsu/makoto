import WovenPrepare
import DispatchRunGuard

/-! The decision observes the current byte, after the first grant or
refusal. The checked index, loaded byte and flag have distinct slots. -/
namespace Makoto.S1.Woven
open Forest (Roots State Delta)

def Shape.take (q : Shape) (a : Roots) (k : Nat) : Bool :=
  match (a 1)[k]? with
  | some (.scalar (.num .u8 y)) => decide (y < q.threshold)
  | _ => false

def Shape.test (q : Shape) (s : Frame) : Option (Bool × Frame) := do
  let site := 19+q.n
  let d := q.flag
  let t ← (execute ⟨6,site⟩ s (.bounds d (.copy (q.n+14)) ⟨1,[]⟩)).toOption
  let u ← (execute ⟨6,site+1⟩ t (.bind (d+1) (.load ⟨1,[.index d]⟩))).toOption
  let v ← (execute ⟨6,site+2⟩ u
    (.bind (d+2) (.binary .lt (.copy (d+1)) (.const (.num .u8 q.threshold))))).toOption
  return (← (Dynamic.flagAt (site+3) v (d+2)).toOption,v)

theorem test_ok {q : Shape} {s : Frame} {a : Roots} {k : Int} (b : q.Bounded) (r : Room q k)
    (base : State q.sizes s a) (idx : s (q.n+14) = some (.num .usize k.toNat)) :
    ∃ t, q.test s = some (q.take a k.toNat,t) ∧ State q.sizes t a ∧
      Delta q.n q.flag q.second s t := by
  have root : 1 < q.n := Nat.lt_of_lt_of_le (by decide) b.1
  have lt : k.toNat < (a 1).length := by
    rw [base.len _ root]
    exact Nat.lt_of_lt_of_le (r.bound root).1 (r.bound root).2
  have hit := List.getElem?_eq_getElem lt
  obtain ⟨y,eq,_⟩ := base.typed _ root _ (List.getElem_mem lt)
  rw [eq] at hit
  let t := setSlot s q.flag (some (.num .usize k.toNat))
  let u := setSlot t (q.flag+1) (some (.num .u8 y))
  let v := setSlot u (q.flag+2) (some (.scalar (.flag (decide (y < q.threshold)))))
  have low : q.sizes.length ≤ q.flag := by unfold Shape.flag Shape.first Shape.n; omega
  have first := Grid.check_at (19+q.n) q.flag (base.root _ root) (base.typed _ root) idx lt
  have stored : State q.sizes t a := base.slot _ low
  have valid : index t q.flag = some k.toNat := by
    have ok := r.fits64 b
    unfold t
    generalize k.toNat = i at ok ⊢
    simp [index,setSlot,Value.num,Forest.fits ok,guard]
  have load := Grid.load_byte (19+q.n+1) (stored.root _ root) valid hit
  have cmp := Dispatch.compare_byte (19+q.n+2) (s := u) (d := q.flag+1) (y := y)
    (if_pos rfl) b.2.2.2.2.2.1
  have flag := Forest.read_flag (19+q.n+3) (q.flag+2) u (decide (y < q.threshold))
  refine ⟨v,?_,(stored.slot _ (by omega)).slot _ (by omega),?_⟩
  · dsimp only [u,t] at load cmp flag
    have choice : q.take a k.toNat = decide (y < q.threshold) := by rw [Shape.take,hit]; rfl
    simp only [Shape.test,choice,first,load,cmp,flag,Except.toOption,
      Bind.bind,Option.bind]
    rfl
  unfold Shape.second
  exact (Delta.slot s _ (by omega) (by omega)).trans ((Delta.slot t _ (by omega) (by omega)).trans
    (Delta.slot u _ (by omega) (by omega)))

end Makoto.S1.Woven
