def originals : Nat → Option Nat
@0@  | _ => none
def realProgram (p : Nat) := match originals p with
  | none => linked p
  | some w => decodeOp imageEnv lookupLimit p {lookup imageTable p with code := w}
def cookieChecks : List Nat := [@1@]
theorem exactBranches (p : Nat) (entry : (originals p).isSome) :
    ∃ target, linked p = some (.go (p+4)) ∧ realProgram p = some (.choose (p+4) target) ∧ p ∈ cookieChecks := by
  unfold originals at entry; split at entry
@2@  · contradiction
