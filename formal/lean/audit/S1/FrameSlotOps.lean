import FrameSlot

/-! Whole-local copies can change the storage of the source slot.
    Indexed writes detach mutable array data after reading the index.
    Arithmetic on payloads remains the typed primitive evaluator. -/

namespace NativeProof.Frames.Storage
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

def rvalue (s : Locals) : TExpr → Option (Live × Locals)
  | .use o => operand s o
  | e => do
    let r ← RuntimeEval.eval (view s) e
    return (⟨.val,r.val⟩,s)

def assign (s : Locals) (pl : Place) (o : TOp) : Option Locals := do
  match pl.index with
  | none =>
    let (x,t) ← operand s o
    store t pl.var x
  | some j =>
    let .number _ value ← o.typed (read (view s)) | none
    let .number _ i ← read (view s) j | none
    let root ← fetch s pl.var
    let .words xs := root.value | none
    guard (i < xs.length)
    store s pl.var (root.modified (.words (xs.set i value)))

def bounds (s : Locals) (d i size : Nat) : Option Locals := do
  let v ← boundsValue i size
  store s d ⟨.val,v⟩

variable {s t : Locals} {x : Live} {e : TExpr} {pl : Place} {o : TOp}

theorem returned {a : Option Value} {v : Value} (ok : a = some v) :
    RuntimeEval.returned a = some ⟨v,ok⟩ := by
  subst a
  rfl

theorem evaluated (ok : rvalue s e = some (x,t)) :
    ∃ r, RuntimeEval.eval (view s) e = some r ∧ r.val = x.value ∧ view t = view s := by
  cases e with
  | use o =>
    obtain ⟨val,same⟩ := copied ok
    refine ⟨⟨x.value,.use val⟩,?_,rfl,same⟩
    simp [RuntimeEval.eval,returned val]
  | _ =>
    simp only [rvalue,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨r,val,rfl,rfl⟩ := ok
    exact ⟨r,val,rfl,rfl⟩

theorem assigned (ok : assign s pl o = some t) :
    ∃ v, o.typed (read (view s)) = some v ∧ writeAt (view s) pl v = some (view t) := by
  rcases pl with ⟨d,proj⟩
  cases proj with
  | none =>
    simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨x,source⟩,got,wrote⟩ := ok
    obtain ⟨val,eq⟩ := copied got
    exact ⟨_,val,by simpa only [writeAt,eq] using stored wrote⟩
  | some j =>
    simp only [assign,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,rhs,ok⟩ := ok
    cases v with
    | flag | words => cases ok
    | number ty value =>
      simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨idx,ix,ok⟩ := ok
      cases idx with
      | flag | words => cases ok
      | number tag i =>
        simp only [Option.bind_eq_some_iff] at ok
        obtain ⟨root,base,ok⟩ := ok
        cases arr : root.value with
        | flag | number => simp [arr] at ok
        | words xs =>
          simp only [arr,Option.bind_eq_some_iff] at ok
          obtain ⟨_,valid,wrote⟩ := ok
          have write := stored wrote
          rw [modifiedValue] at write
          have found := readAt base
          rw [arr] at found
          simp [guard] at valid
          exact ⟨_,rhs,by simp [writeAt,ix,found,valid,write,guard]⟩

theorem bounded {d i size : Nat} (ok : bounds s d i size = some t) :
    storeBounds (view s) d i size = some (view t) := by
  simp only [bounds,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨v,val,wrote⟩ := ok
  simp [storeBounds,val]
  exact stored wrote

end NativeProof.Frames.Storage
