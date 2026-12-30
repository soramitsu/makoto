import HostTypedRejoinTransfer

/-! Even an immutable loan at an intervening parent call can only
    mention names found in the caller before that argument was read. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full Raw.Full.Calls
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {k j : Nat} {s t : Store} {v root : Raw.Full.Value} {p : Schema.Program}
    {q : Schema.Place} {path : List Nat} {slice : Bool} {looks : Loans} {back : Targets}

theorem beneath (atPath : Raw.Full.get path root = some v)
    (inValue : k ∈ v.owners) : k ∈ root.owners := by
  induction path generalizing root with
  | nil => cases atPath; exact inValue
  | cons i path ih =>
    cases root with
    | node tag xs =>
      simp only [Raw.Full.get,Option.bind_eq_bind,Option.bind_eq_some_iff] at atPath
      obtain ⟨child,index,next⟩ := atPath
      rw [Raw.Full.Value.owners]
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨child,List.mem_of_getElem? index,ih next⟩))

theorem borrowed (hit : Raw.Full.view s q slice = some v)
    (inside : k ∈ v.owners) : k ∈ s.inventory := by
  apply List.mem_append.mpr
  right
  unfold Raw.Full.view at hit
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨w,source,_,_,rfl⟩ := hit
    obtain ⟨slot,seen,_⟩ := rowed source
    refine List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? slot,beneath seen ?_⟩
    simp only [Row.value,Raw.Full.Value.owners,Kind.owns,List.nil_append,List.mem_flatMap] at inside
    obtain ⟨elem,member,active⟩ := inside
    rw [Raw.Full.Value.owners]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨elem,
      List.mem_of_mem_take (List.mem_of_mem_drop member),active⟩))
  obtain ⟨_,_,source,_⟩ := loadAt hit
  obtain ⟨slot,seen⟩ := atPlace source
  exact List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? slot,beneath seen inside⟩

theorem absent {mode : ParamMode} {arg : Arg}
    (ok : pass p slice s j mode arg = some (v,looks,back,t)) (free : k ∉ s.inventory) :
    k ∉ v.owners ∧ k ∉ t.inventory := by
  have cnt := (Calls.passed ok).2.2.2 k
  rw [List.count_eq_zero_of_not_mem free] at cnt
  have out := List.count_eq_zero.mp (Nat.add_eq_zero_iff.mp cnt).1
  refine ⟨?_,out⟩
  by_cases plain : looks.isEmpty = true
  · rw [if_pos plain] at cnt
    exact List.count_eq_zero.mp (Nat.add_eq_zero_iff.mp cnt).2
  unfold pass at ok
  split at ok <;> try contradiction
  all_goals simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Prod.exists] at ok
  · obtain ⟨_,_,_,_,rfl,_⟩ := ok; contradiction
  · obtain ⟨_,read,rfl,_⟩ := ok; exact fun mem => free (borrowed read mem)
  · obtain ⟨_,_,_,_,rfl,_⟩ := ok; simp [Constant.owners]
  · obtain ⟨_,_,_,_,rfl,_⟩ := ok; contradiction
  · obtain ⟨_,_,_,rfl,_⟩ := ok; contradiction

theorem borrowedAll {params : List Param} {args : List Arg} {e : Nat → Bool}
    {vs : List Raw.Full.Value} (ok : lend p e s j params args = some (vs,looks,back,t))
    (free : k ∉ s.inventory) : k ∉ vs.flatMap Raw.Full.Value.owners := by
  induction params generalizing j s args vs looks back with
  | nil =>
    cases args <;> simp only [lend,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ok
    obtain ⟨rfl,_⟩ := ok
    simp
  | cons x rest ih =>
    cases args with
    | nil => simp [lend] at ok
    | cons a args =>
      simp only [lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨_,_,_,_,one,_,_,_,_,more,rfl,rfl,rfl,rfl⟩ := ok
      obtain ⟨first,later⟩ := absent one free
      rw [List.flatMap_cons]
      exact fun mem => (List.mem_append.mp mem).elim first (ih more later)

#print axioms beneath
#print axioms borrowed
#print axioms absent
#print axioms borrowedAll
end Makoto.S1.Cooperative.Network.Typed.Rejoin
