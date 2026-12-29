import FrameRawTypes

/-! Copy, loan and move arguments preserve the signature. The suspended
    caller remains well typed even when several arguments alias. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

def matched : List Value → List Ty → Prop
  | [],[] => True
  | v::vs,t::ts => Fits v t ∧ matched vs ts
  | _,_ => False

variable {ts : List Ty} {s : Slots} {args : List TArg} {vs : List Value}
    {ps : List (Mode × Ty)}

theorem count (ok : matched vs ts) : vs.length = ts.length := by
  induction vs generalizing ts with
  | nil => cases ts <;> simp_all [matched]
  | cons v vs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts => exact congrArg Nat.succ (ih ok.2)

private theorem found {i : Nat} {v : Value} {t : Ty} (ok : matched vs ts)
    (get : vs[i]? = some v) (decl : ts[i]? = some t) : Fits v t := by
  induction vs generalizing ts i with
  | nil => simp at get
  | cons x xs ih =>
    cases ts with
    | nil => simp at decl
    | cons y ys =>
      cases i with
      | zero =>
        simp at get decl
        subst x y
        exact ok.1
      | succ i => exact ih ok.2 get decl

theorem extended (same : ts.take ps.length = ps.map Prod.snd)
    (ok : matched vs (ps.map Prod.snd)) : Typed ts (setup ts.length vs) := by
  have size := count ok
  rw [List.length_map] at size
  have le := congrArg List.length same
  simp only [List.length_take,List.length_map] at le
  constructor
  · simp [setup]; omega
  intro i v t readAt decl
  by_cases inside : i < vs.length
  · have got : vs[i]? = some v := by
      simp [RuntimeFrame.read,setup,List.getElem?_append,inside] at readAt
      simpa [inside] using readAt
    apply found ok got
    rw [← same]
    simp [← size,inside,decl]
  · simp [RuntimeFrame.read,setup,List.getElem?_append,inside,List.getElem?_replicate] at readAt
    split at readAt <;> cases readAt

theorem arguments (ok : Typed ts s) (inf : args.mapM (TArg.infer ts) = some ps)
    (hit : args.mapM (input s) = some vs) : matched vs (ps.map Prod.snd) := by
  induction args generalizing vs ps with
  | nil => simp at inf hit; simp [inf,hit,matched]
  | cons a args ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at inf hit
    obtain ⟨p,head,tail,more,rfl⟩ := inf
    obtain ⟨v,read,vals,rest,rfl⟩ := hit
    refine ⟨?_,ih more rest⟩
    cases a with
    | value o =>
      simp [TArg.infer,Option.bind_eq_some_iff] at head
      obtain ⟨t,ty,rfl⟩ := head
      exact picked ok ty read
    | shared i | mutable i =>
      simp [TArg.infer,Option.bind_eq_some_iff] at head
      obtain ⟨t,ty,rfl⟩ := head
      exact ok.2 i _ _ read ty

theorem dropped (ok : Typed ts s) (a : TArg) : Typed ts (transfer s a) := by
  refine ⟨?_,fun i v t h => ok.2 i v t (restrict (fun _ _ hit => hit) a i v h)⟩
  cases a <;> simp [transfer,ok.1]

theorem waiting (ok : Typed ts s) (argv : List TArg) : Typed ts (suspended s argv) := by
  induction argv generalizing s with
  | nil => exact ok
  | cons a args ih => exact ih (dropped ok a)

theorem written {i : Nat} {t : Ty} {v : Value} {next : Slots}
    (ok : Typed ts s) (dest : ts[i]? = some t) (fits : Fits v t)
    (hit : put s i v = some next) : Typed ts next := by
  obtain ⟨out,eq,typed⟩ := put_typed _ _ _ _ _ ok dest fits
  cases Option.some.inj (eq.symm.trans hit)
  exact typed

private theorem restoreAt {finals next : Slots} {start : Nat}
    (ok : Typed ts s) (inf : args.mapM (TArg.infer ts) = some ps)
    (contents : ∀ i t v, (ps.map Prod.snd)[i]? = some t → read finals (start+i) = some v → Fits v t)
    (hit : restore finals start s args = some next) : Typed ts next := by
  induction args generalizing s finals start ps with
  | nil => cases Option.some.inj hit; exact ok
  | cons a args ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at inf
    obtain ⟨p,head,tail,more,rfl⟩ := inf
    have shifted : ∀ i t v, (tail.map Prod.snd)[i]? = some t →
        read finals (start+1+i) = some v → Fits v t := by
      intro i t v declared found
      apply contents (i+1) _ _ declared
      rw [show start+(i+1) = start+1+i by omega]
      exact found
    cases a with
    | mutable k =>
      simp [TArg.infer,Option.bind_eq_some_iff] at head
      obtain ⟨t,dest,rfl⟩ := head
      simp only [restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨v,found,next,wrote,last⟩ := hit
      apply ih (written ok dest (contents 0 _ _ rfl found) wrote) more _ last
      intro i t v decl readAt
      exact shifted _ _ _ decl (restrict (fun _ _ h => h) (.mutable start) _ _ readAt)
    | shared | value => exact ih ok more shifted hit

theorem restored {finals next : Slots} {localTypes : List Ty}
    (ok : Typed ts s) (inf : args.mapM (TArg.infer ts) = some ps)
    (child : Typed localTypes finals) (same : localTypes.take ps.length = ps.map Prod.snd)
    (hit : Cursor.writeRoots (Cursor.truncate finals args.length) s
      (Cursor.entries 0 args) = some next) : Typed ts next := by
  rw [Cursor.prefixRestore] at hit
  apply restoreAt ok inf _ hit
  intro i t v decl readAt
  have within := (List.getElem?_eq_some_iff.mp decl).choose
  rw [List.length_map] at within
  rw [← same,List.getElem?_take_of_lt within] at decl
  rw [Nat.zero_add] at readAt
  exact child.2 _ _ _ readAt decl

end NativeProof.Frames.Raw
