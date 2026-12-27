import EchoRecordOps

/-! One proof for the two emitted overflow tests. Every write below
    the block's first temporary is excluded, even on the shorter path. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

structure Temps (a : Nat) : Prop where
  zero : types[a]? = some (.Int .U64)
  one : types[a+1]? = some (.Int .U64)
  two : types[a+2]? = some .Bool
  three : types[a+3]? = some (.Int .U64)
  four : types[a+4]? = some (.Int .U64)
  five : types[a+5]? = some (.Int .U64)

variable {p : Schema.Program} {g : Func} {u : Store} {x y : Int}
  {a i field arg : Nat} {sp : Spans}

def First (u t : Store) (a : Nat) := ∀ j, j < a → t.locals[j]? = u.locals[j]?

theorem counterRun (h : Local p g) (sp : Spans) (i : Nat)
    (ok : Good p g u) (temps : Temps a) (positive : 0 < a)
    (read : ∀ t : Store, t.locals[0]? = u.locals[0]? → load t ⟨0,[.Field field]⟩ = some (word x))
    (argVal : u.locals[arg]? = some (word y)) (earlier : arg < a)
    (wx : Word x) (wy : Word y) :
    ∃ t, Exec p g (counter sp i a field arg) u t 8 ∧ Good p g t ∧
      t.locals[a+5]? = some (word (inc x y)) ∧ First u t a := by
  obtain ⟨range,guarded,_,sat,_⟩ := StatsRefinement.saturated h.stats wx wy
  let v := put u a (word x)
  let w := put v (a+1) (word (top-y))
  let b := decide (x ≤ top-y)
  let z := put w (a+2) (bit b)
  have first := loadOp h ok temps.zero (read u rfl) wx
  have delta : v.locals[arg]? = some (word y) := (same (by omega : a ≠ arg)).trans argVal
  have second := subOp h first.good temps.one delta range
  have left : w.locals[a]? = some (word x) := (same (by omega : a+1 ≠ a)).trans first.value
  have third := leOp h second.good temps.two left second.value
  have unchanged : First u z a := by
    intro j lt
    exact (same (by omega : a+2 ≠ j)).trans
      ((same (by omega : a+1 ≠ j)).trans (same (by omega : a ≠ j)))
  let yes : Block := [⟨loadKind (a+4) field,i+4,sp (i+4)⟩,⟨addKind (a+3) (a+4) arg,i+5,sp (i+5)⟩]
  let no : Block := [⟨maxKind (a+3),i+6,sp (i+6)⟩]
  have choose : ∃ t, Exec p g (if b then yes else no) z t 2 ∧ Good p g t ∧
      t.locals[a+3]? = some (word (inc x y)) ∧ First z t a := by
    by_cases fits : x ≤ top-y
    · have choice : b = true := decide_eq_true fits
      have sum : inc x y = x+y := if_pos fits
      rw [if_pos choice,sum]
      have fourth := loadOp h third.good temps.four (read z (unchanged 0 positive)) wx
      let mid := put z (a+4) (word x)
      have rhs : mid.locals[arg]? = some (word y) :=
        (same (by omega : a+4 ≠ arg)).trans ((unchanged arg earlier).trans argVal)
      have fifth := addOp h fourth.good temps.three fourth.value rhs (guarded fits)
      exact ⟨_,(fourth.step _ _).append (fifth.step _ _),fifth.good,fifth.value,
        fun j lt => (same (by omega : a+3 ≠ j)).trans (same (by omega : a+4 ≠ j))⟩
    · have choice : b = false := decide_eq_false fits
      have sum : inc x y = top := if_neg fits
      rw [if_neg (by rw [choice]; decide),sum]
      have fourth := maxOp h third.good temps.three
      exact ⟨_,(fourth.step _ _).pad (by decide),fourth.good,fourth.value,
        fun j lt => same (by omega : a+3 ≠ j)⟩
  obtain ⟨t,ran,good,value,keep⟩ := choose
  have last := copyOp h good temps.five value sat
  have choiceStep := Exec.branch (i := i+3) (sp := sp (i+3))
    (branchOp g third.value yes no) third.good.typed ran
  have all := (((first.step i (sp i)).append (second.step (i+1) (sp (i+1)))).append
    (third.step (i+2) (sp (i+2)))).append choiceStep
  exact ⟨_,all.append (last.step (i+7) (sp (i+7))),last.good,last.value,
    fun j lt => (same (by omega : a+5 ≠ j)).trans ((keep j lt).trans (unchanged j lt))⟩

theorem clampRun (h : Local p g) (sp : Spans) (ok : Good p g u)
    (left : u.locals[14]? = some (word x)) (right : u.locals[8]? = some (word y))
    (wx : Word x) (wy : Word y) :
    ∃ t, Exec p g (clamp sp) u t 5 ∧ Good p g t ∧
      t.locals[17]? = some (word (if x ≤ y then x else y)) ∧ First u t 15 := by
  let b := decide (x ≤ y)
  let v := put u 15 (bit b)
  have first := leOp h ok (i := 15) rfl left right
  let yes : Block := [⟨copyKind 16 14,18,sp 18⟩]
  let no : Block := [⟨copyKind 16 8,19,sp 19⟩]
  let z := if x ≤ y then x else y
  let w := put v 16 (word z)
  have step : Exec p g (if b then yes else no) v w 1 ∧ Good p g w ∧
      w.locals[16]? = some (word z) ∧ Word z := by
    by_cases le : x ≤ y
    · have slot : v.locals[14]? = some (word x) := (same (by decide : 15 ≠ 14)).trans left
      have op := copyOp h first.good (i := 16) rfl slot wx
      have eq : z = x := if_pos le
      have test : b = true := decide_eq_true le
      unfold w
      rw [if_pos test,eq]
      exact ⟨op.step _ _,op.good,op.value,wx⟩
    · have slot : v.locals[8]? = some (word y) := (same (by decide : 15 ≠ 8)).trans right
      have op := copyOp h first.good (i := 16) rfl slot wy
      have eq : z = y := if_neg le
      have test : b = false := decide_eq_false le
      unfold w
      rw [if_neg (by rw [test]; decide),eq]
      exact ⟨op.step _ _,op.good,op.value,wy⟩
  obtain ⟨ran,good,slot,range⟩ := step
  have branch := Exec.branch (i := 17) (sp := sp 17) (branchOp g first.value yes no) first.good.typed ran
  have last := copyOp h good (i := 17) rfl slot range
  exact ⟨_,((first.step 16 (sp 16)).append branch).append (last.step 20 (sp 20)),
    last.good,last.value,fun j lt => (same (by omega : 17 ≠ j)).trans
      ((same (by omega : 16 ≠ j)).trans (same (by omega : 15 ≠ j)))⟩

end Makoto.S1.EchoLock.Record
