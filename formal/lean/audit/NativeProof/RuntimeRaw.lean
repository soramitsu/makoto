import audit.NativeProof.RuntimeOperators

/-! Ordinary typed rvalue execution with the production arithmetic dispatch,
without carrying proof objects or using the erased Core evaluator. -/
namespace NativeProof.RuntimeRaw
open TypeErasure CoreExec RuntimeFrame RuntimeRvalue

def value (s : Slots) : TExpr → Option Value
  | .use o => o.typed (read s)
  | .binary op x y => do
    RuntimeOperators.source op (← x.typed (read s)) (← y.typed (read s))
  | .neg o => do
    let .flag b ← o.typed (read s) | none
    return .flag (!b)
  | .load p => atPlace s p
  | .len p => do
    let .words ns ← atPlace s p | none
    return .number .size ns.length
  | .array xs => return .words (← xs.mapM (readWord s))
  | .repeat o n => return .words (List.replicate n (← readWord s o))

/-- A successful local source evaluation has a checked derivation. Its only
representation bound here is that an addressable Rust array fits usize. -/
theorem success (ts : List Ty) (s : Slots) (frame : Typed ts s)
    (lengths : ∀ p ns, atPlace s p = some (.words ns) → ns.length < 2^64)
    (e : TExpr) (t : Ty) (inferred : e.infer ts = some t) (v : Value) (got : value s e = some v) :
    Eval s e v := by
  cases e with
  | use o => exact .use got
  | load p => exact .load got
  | neg o =>
    cases h : o.typed (read s) with
    | none => simp [value,h] at got
    | some a => cases a with
      | flag b => simp [value,h] at got; subst v; exact .boolNot h
      | words _ | number _ _ => simp [value,h] at got
  | len p =>
    cases h : atPlace s p with
    | none => simp [value,h] at got
    | some a => cases a with
      | words ns => simp [value,h] at got; subst v; exact .len h (lengths p ns h)
      | flag _ | number _ _ => simp [value,h] at got
  | array os =>
    cases h : os.mapM (readWord s) with
    | none => simp [value,h] at got
    | some values => simp [value,h] at got; subst v; exact .array h
  | «repeat» o n =>
    cases h : readWord s o with
    | none => simp [value,h] at got
    | some x => simp [value,h] at got; subst v; exact .repeated h
  | binary op x y =>
    cases tx : x.infer ts with
    | none => simp [TExpr.infer,tx] at inferred
    | some a =>
      cases ty : y.infer ts with
      | none => simp [TExpr.infer,tx,ty] at inferred
      | some b =>
        simp [TExpr.infer,tx,ty] at inferred
        cases ox : x.typed (read s) with
        | none => simp [value,ox] at got
        | some vx =>
          cases oy : y.typed (read s) with
          | none => simp [value,ox,oy] at got
          | some vy =>
            simp [value,ox,oy] at got
            have rx := operand_fits _ _ frame.2 x vx a tx ox
            have ry := operand_fits _ _ frame.2 y vy b ty oy
            have same := RuntimeOperators.typed op vx vy a b t rx ry inferred
            have pick := same.trans got
            cases computed : RuntimeEval.bin op vx vy with
            | none => rw [computed] at pick; contradiction
            | some z =>
              rw [computed] at pick
              have eq : z.val = v := Option.some.inj pick
              exact eq ▸ Eval.binary ox oy z.property

theorem erases (ts : List Ty) (s : Slots) (frame : Typed ts s)
    (lengths : ∀ p ns, atPlace s p = some (.words ns) → ns.length < 2^64)
    (e : TExpr) (t : Ty) (inferred : e.infer ts = some t) (v : Value) (got : value s e = some v) :
    CoreExec.expr (erase s) e.erase = some v.erase :=
  eval_erases (success ts s frame lengths e t inferred v got)

end NativeProof.RuntimeRaw
