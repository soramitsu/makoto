import HostProjectedRowsAdmission
import HostProjectedGoalAdmission

/-! Lending and restoring a whole slice can switch its physical
    header between array and vector. Preserve every logical element. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {row : Full.Row} {slice : Bool}

def Slot (s : Store) (i : Nat) (v : Full.Value) : Prop :=
  (s.locals[i]?).map Goal.image = some (Goal.image v)

theorem wholeRow (ok : rowAt s ⟨i,[]⟩ = some row) :
    ∃ k xs, row = ⟨.node k xs,[],k,xs,0,xs.length⟩ ∧
      s.locals[i]? = some (.node k xs) ∧ k.row = true := by
  simp only [rowAt,cut,locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,_,_,⟨⟨kind,xs⟩,slot,_,rfl,_,found,rfl,rfl,rfl⟩,_,isRow,rfl⟩ := ok
  rw [Lengths.noPath] at found
  cases found
  exact ⟨kind,xs,rfl,slot,isRow⟩

theorem sameRow (ok : rowAt s ⟨i,[]⟩ = some row) : Slot s i row.value := by
  obtain ⟨k,xs,rfl,slot,isRow⟩ := wholeRow ok
  cases k <;> try contradiction
  all_goals simp [Slot,slot,Row.value,Goal.image,Goal.label]

theorem viewed (ok : Full.view s ⟨i,[]⟩ slice = some v) : Slot s i v := by
  unfold Full.view at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨w,read,_,_,rfl⟩ := ok
    exact sameRow read
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp [Slot,(Goal.loadSlot ok).1]

theorem taken (ok : Full.take s ⟨i,[]⟩ slice = some (v,t)) : Slot s i v := by
  unfold Full.take at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨w,read,_,_,_,_,_,_,rfl,rfl⟩ := ok
    exact sameRow read
  simp only [locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,_,_,⟨_,slot,_,rfl,_,found,rfl,rfl,rfl⟩,_,_,_,_,_,_,rfl,_⟩ := ok
  rw [Lengths.noPath] at found
  cases found
  simp [Slot,slot]

theorem assigned (ok : Full.assign s ⟨i,[]⟩ v = some t) : Slot t i v := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp [Slot,Static.slotEq (Goal.assignSlot ok).2]

theorem given (ok : give s ⟨i,[]⟩ v = some t) : Slot t i v := by
  unfold give at ok
  split at ok
  · exact assigned ok
  rename_i row read
  obtain ⟨k,xs,rfl,_,isRow⟩ := wholeRow read
  split at ok <;> try contradiction
  simp [Option.bind_eq_bind,Option.bind_eq_some_iff,Row.fill,patch] at ok
  obtain ⟨_,put⟩ := ok
  cases k <;> try contradiction
  all_goals simp [Slot,Static.slotEq put,Goal.image,Goal.label]

#print axioms wholeRow
#print axioms sameRow
#print axioms viewed
#print axioms taken
#print axioms assigned
#print axioms given
end Makoto.S1.HostReserve.Projected.Callee
