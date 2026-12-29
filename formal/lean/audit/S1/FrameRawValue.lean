import FrameRawTypes

/-! Executable host rvalues. The only representation check outside
    RuntimeRaw is that the length of the actual vector fits usize. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

open RuntimeRvalue

def value (s : Slots) (e : TExpr) : Option Value := do
  let v ← RuntimeRaw.value s e
  match e,v with
  | .len _, .number _ n => guard (n < 2^64); return v
  | _,_ => return v

theorem representable (s : Slots) (e : TExpr)
    (fit : ∀ p ns, e = .len p → atPlace s p = some (.words ns) → ns.length < 2^64) :
    value s e = RuntimeRaw.value s e := by
  cases e with
  | len p =>
    cases h : atPlace s p with
    | none => simp [value,RuntimeRaw.value,h]
    | some v =>
      cases v with
      | flag | number => simp [value,RuntimeRaw.value,h]
      | words ns => simp [value,RuntimeRaw.value,h,guard,fit p ns rfl h]
  | _ => simp [value]

private theorem noReturn {α : Type} {a : Option α} (h : a = none) :
    RuntimeEval.returned a = none := by subst a; rfl

private theorem returned {α : Type} {a : Option α} {v : α} (h : a = some v) :
    RuntimeEval.returned a = some ⟨v,h⟩ := by subst a; rfl

theorem projection {ts : List Ty} {s : Slots} {e : TExpr} {t : Ty}
    (ok : Typed ts s) (inf : e.infer ts = some t) :
    (RuntimeEval.eval s e).map Subtype.val = value s e := by
  cases e with
  | use o =>
    cases h : o.typed (read s) with
    | none => simp [RuntimeEval.eval,noReturn h,value,RuntimeRaw.value,h]
    | some v => simp [RuntimeEval.eval,returned h,value,RuntimeRaw.value,h]
  | load p =>
    cases h : atPlace s p with
    | none => simp [RuntimeEval.eval,noReturn h,value,RuntimeRaw.value,h]
    | some v => simp [RuntimeEval.eval,returned h,value,RuntimeRaw.value,h]
  | neg o =>
    simp only [RuntimeEval.eval]
    split
    · rename_i b h
      simp [value,RuntimeRaw.value,h]
    · rename_i no
      cases h : o.typed (read s) with
      | none => simp [value,RuntimeRaw.value,h]
      | some v =>
        cases v with
        | flag b => exact (no b h).elim
        | number | words => simp [value,RuntimeRaw.value,h]
  | len p =>
    simp only [RuntimeEval.eval]
    split
    · rename_i ns h
      by_cases size : ns.length < 2^64 <;> simp [size,value,RuntimeRaw.value,h,guard]
      rfl
    · rename_i no
      cases h : atPlace s p with
      | none => simp [value,RuntimeRaw.value,h]
      | some v =>
        cases v with
        | words ns => exact (no ns h).elim
        | number | flag => simp [value,RuntimeRaw.value,h]
  | array os =>
    cases h : os.mapM (readWord s) with
    | none => simp [RuntimeEval.eval,noReturn h,value,RuntimeRaw.value,h]
    | some ns => simp [RuntimeEval.eval,returned h,value,RuntimeRaw.value,h]
  | «repeat» o count =>
    cases h : readWord s o with
    | none => simp [RuntimeEval.eval,noReturn h,value,RuntimeRaw.value,h]
    | some n => simp [RuntimeEval.eval,returned h,value,RuntimeRaw.value,h]
  | binary op x y =>
    simp only [TExpr.infer,Option.bind_eq_bind,Option.bind_eq_some_iff] at inf
    obtain ⟨_,a,_,b,out⟩ := inf
    cases u : x.typed (read s) with
    | none => simp [RuntimeEval.eval,noReturn u,value,RuntimeRaw.value,u]
    | some left =>
      cases v : y.typed (read s) with
      | none => simp [RuntimeEval.eval,returned u,noReturn v,value,RuntimeRaw.value,u,v]
      | some right =>
        have same := RuntimeOperators.typed op _ _ _ _ _ (picked ok a u) (picked ok b v) out
        simp [RuntimeEval.eval,returned u,returned v,value,RuntimeRaw.value,u,v,← same]

end NativeProof.Frames.Raw
