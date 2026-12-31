import HostProjectedLengthMove

/-! Taking or viewing a whole parameter can replace its vector
    header with an array of elements. It preserves the exact count, even
    for an empty parameter or one with unused capacity. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

variable {w : Full.Row} {v : Full.Value} {key : Observation} {slice : Bool}

theorem noPath (v : Full.Value) : Full.get [] v = some v := by cases v; rfl

theorem rootRow (ok : rowAt s ⟨i,[]⟩ = some w) :
    s.locals[i]? = some w.root ∧ w.root.kind.row = true ∧
    w.hi-w.lo = w.root.children.length ∧ w.value.children.length = w.root.children.length := by
  simp only [rowAt,cut,locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,_,_,⟨_,slot,_,rfl,_,found,rfl,rfl,rfl⟩,_,row,rfl⟩ := ok
  rw [noPath] at found
  cases found
  exact ⟨slot,row,by simp,by simp [Row.value,Full.Value.children]⟩

theorem whole (ok : rowAt s ⟨i,[]⟩ = some w) (seen : shows w.value key) :
    At s.locals i key := by
  obtain ⟨slot,valid,_,eq⟩ := rootRow ok
  cases key with
  | word x =>
    change Full.Value.node .array _ = number x .Usize at seen
    cases seen
  | size n => exact ⟨_,slot,valid,eq.symm.trans seen.2⟩

theorem shared (ok : Full.view s ⟨i,[]⟩ slice = some v) (seen : shows v key) :
    At s.locals i key := by
  unfold Full.view at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨w,read,_,_,rfl⟩ := ok
    exact whole read seen
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  exact ⟨_,(Goal.loadSlot ok).1,seen⟩

theorem exclusive (ok : Full.take s ⟨i,[]⟩ slice = some (v,t)) (seen : shows v key) :
    At s.locals i key := by
  unfold Full.take at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨w,read,_,_,_,_,_,_,rfl,rfl⟩ := ok
    exact whole read seen
  simp only [locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨_,_,_,⟨_,slot,_,rfl,_,found,rfl,rfl,rfl⟩,_,_,_,_,_,_,rfl,_⟩ := ok
  rw [noPath] at found
  cases found
  exact ⟨_,slot,seen⟩

#print axioms noPath
#print axioms rootRow
#print axioms whole
#print axioms shared
#print axioms exclusive
end Makoto.S1.HostReserve.Projected.Lengths
