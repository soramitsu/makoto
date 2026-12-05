namespace Norito.Release.GuardPackage

/-- Every raw BL to the imported Darwin failure stub, including any call
outside the functions covered by the proposed evidence. -/
def failureCalls (dest : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | pc, w::rest =>
    let following := failureCalls dest (pc+4) rest
    if w >>> 26 == 37 && Norito.Native.Flow.target pc (w % 2^26) 26 == some dest
    then pc :: following else following

/- Include the complete, universally quantified statement of an existing
kernel theorem as a conjunct. The theorem itself supplies its proof. -/
open Lean Elab Term in
elab "claim_of% " c:ident : term => do
  let ci ← getConstInfo c.getId
  match ci with
  | .thmInfo th => return th.type
  | _ => throwError "expected a theorem: {c}"

end Norito.Release.GuardPackage
