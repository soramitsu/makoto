import audit.NativeProof.ScopedEquality

namespace NativeProof.MutableScopedEquality
open BinderRead DirectLet

abbrev Result := Locals × State × Except Error Val

private def dispatch (l : Locals) (s : State) : Val → Val → Result
  | .int a, .int b =>
      match DirectEquality.eqRows s.arena a b with
      | some (arena, i) => (l, {s with arena}, .ok (.prop i))
      | none => (l, s, .error .invalid)
  | _, _ => (l, s, .error .invalid)

/-- Integer equality dispatch happens after both operand visits. Failure of
either visit returns its current state, including its new length facts. -/
def compare (b : Bound) (cap : Nat) (l : Locals) (s : State) (a z : Expr) : Result :=
  match runMutable b cap l s a with
  | (leftLocals, mid, .error f) => (leftLocals, mid, .error f)
  | (leftLocals, mid, .ok x) =>
      match runMutable b cap leftLocals mid z with
      | (rightLocals, out, .error f) => (rightLocals, out, .error f)
      | (rightLocals, out, .ok y) => dispatch rightLocals out x y

/-- When the right visit fails, its diagnostic and allocations survive even
if the left result could never take the integer equality arm. -/
theorem right_failure (b : Bound) (cap : Nat) (l : Locals) (s mid out : State)
    (a z : Expr) (x : Val) (f : Error)
    (left : DirectLet.run b cap l s a = (mid, .ok x))
    (right : DirectLet.run b cap l mid z = (out, .error f)) :
    compare b cap l s a z = (l, out, .error f) := by
  simp [compare, scope_restored, left, right]

theorem wrong_carrier (b : Bound) (cap : Nat) (l : Locals) (s mid out : State)
    (a z : Expr) (x y : Val)
    (left : DirectLet.run b cap l s a = (mid, .ok x))
    (right : DirectLet.run b cap l mid z = (out, .ok y))
    (wrong : carrier x ≠ .int ∨ carrier y ≠ .int) :
    compare b cap l s a z = (l, out, .error .invalid) := by
  cases x <;> cases y <;> simp_all [compare, scope_restored, dispatch, carrier]

theorem locals_restored (b : Bound) (cap : Nat) (l : Locals) (s : State) (a z : Expr) :
    (compare b cap l s a z).1 = l := by
  cases first : DirectLet.run b cap l s a with
  | mk mid x =>
    cases x with
    | error => simp [compare,scope_restored,first]
    | ok x =>
      cases second : DirectLet.run b cap l mid z with
      | mk out y =>
        cases y with
        | error => simp [compare,scope_restored,first,second]
        | ok y =>
          cases x <;> cases y <;> simp [compare,scope_restored,first,second,dispatch]
          split <;> rfl

/-- Successful integer comparisons yield the identical state and root as
the comparison consumed by the source-truth and kernel-replay theorems. -/
theorem success_iff (b : Bound) (cap : Nat) (l : Locals) (s out : State) (a z : Expr) (i : Nat) :
    compare b cap l s a z = (l, out, .ok (.prop i)) ↔
      ScopedEquality.lower b cap l s a z = some (out, i) := by
  cases first : DirectLet.run b cap l s a with
  | mk mid x =>
    cases x with
    | error => simp [compare,scope_restored,ScopedEquality.lower,ScopedEquality.integer,first]
    | ok x =>
      cases second : DirectLet.run b cap l mid z with
      | mk afterRight y =>
        cases y with
        | error => cases x <;> simp [compare,scope_restored,first,second,ScopedEquality.lower,ScopedEquality.integer]
        | ok y =>
          cases x <;> cases y <;>
            simp [compare,scope_restored,first,second,dispatch,ScopedEquality.lower,ScopedEquality.integer]
          case int.int row other =>
            cases accepted : DirectEquality.eqRows afterRight.arena row other with
            | none => simp
            | some p => obtain ⟨arena,root⟩ := p; simp

end NativeProof.MutableScopedEquality
