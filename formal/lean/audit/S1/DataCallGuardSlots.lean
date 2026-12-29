import DataCallGuardCompare

/-! A direct operation may lend mutable places and write the returned
    values. Its arguments and result destination bound the set of caller
    slots affected by both the loan and the return. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Program} {s t r : Store} {i k : Nat} {slice : Bool} {m : ParamMode}
    {v : Value} {a : Arg} {xs : List Arg} {qs : List Param} {vs : List Value}
    {looks : Loans} {back : Targets} {q : Place} {e : Nat → Bool} {views : List Nat}
    {outs : List (Option Place × Value)} {dst : Option Nat}

private theorem returned (ok : pass p slice s k m a = some (v,looks,back,t))
    (mem : some q ∈ back.map Prod.snd) : q.localId ∈ claimed a := by
  unfold pass at ok
  split at ok <;> try contradiction
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq,Prod.exists] at ok
    obtain ⟨_,rest⟩ := ok
    simp only [claimed]
    grind

theorem targetRoots (ok : lend p e s k qs xs = some (vs,looks,back,t))
    (mem : some q ∈ back.map Prod.snd) : q.localId ∈ xs.flatMap claimed := by
  induction qs generalizing s k xs vs looks back with
  | nil =>
    cases xs <;> simp only [lend,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ok
    obtain ⟨_,_,rfl,_⟩ := ok
    contradiction
  | cons arg qs ih =>
    cases xs with
    | nil => simp [lend] at ok
    | cons a xs =>
      simp only [lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨v,x,y,u,first,ws,ys,z,r,rest,rfl,rfl,rfl,rfl⟩ := ok
      simp only [List.map_append,List.mem_append] at mem
      rw [List.flatMap_cons,List.mem_append]
      exact mem.imp (returned first) (ih rest)

theorem collectedAt (ok : collect views back s = some (outs,t)) :
    outs.map Prod.fst = back.map Prod.snd := by
  induction back generalizing s outs with
  | nil => cases ok; rfl
  | cons e back ih =>
    obtain ⟨k,q⟩ := e
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
    obtain ⟨_,_,_,_,_,_,_,rest,rfl,rfl⟩ := ok
    simp only [List.map_cons,ih rest]

theorem restoredAt (away : ∀ q, some q ∈ outs.map Prod.fst → i ≠ q.localId)
    (ok : restore views outs s = some t) : Same i s t := by
  induction outs generalizing s with
  | nil => cases ok; exact .refl
  | cons h tail ih =>
    obtain ⟨x,v⟩ := h
    have remaining : ∀ q, some q ∈ tail.map Prod.fst → i ≠ q.localId :=
      fun q mem => away q (List.mem_cons_of_mem _ mem)
    cases x with
    | none =>
      simp only [restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,rest⟩ := ok
      exact ih remaining rest
    | some q =>
      simp only [restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,put,rest⟩ := ok
      exact (giveSame (away q (.head _)) put).trans (ih remaining rest)

theorem resultAt (far : i ∉ dst.toList) (ok : result views s v dst = some t) : Same i s t := by
  cases dst <;> simp only [result,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  · obtain ⟨_,_,rfl⟩ := ok
    exact .refl
  · rename_i l
    obtain ⟨_,_,put⟩ := ok
    exact assignSame (q := ⟨l,[]⟩) (by simpa using far) put

#print axioms targetRoots
#print axioms collectedAt
#print axioms restoredAt
#print axioms resultAt
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
