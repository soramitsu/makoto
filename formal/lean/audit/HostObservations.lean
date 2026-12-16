import Makoto.V2
import Lean

/- Check the snapshot and H4 observations of chapter 04 §§9.8 and 9.12.
   The elaborated argument order follows the host ABI. Used prefixes are
   lists, lengths are integers and the output buffer is never an input. -/
open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let i := mkConst ``Int
  let b := mkApp (mkConst ``List [Level.zero]) i
  let signatures := #[
    (`Makoto.V2.Env.lookup, [b, b], i),
    (`Makoto.V2.Host.os_x25519_public, [b], b),
    (`Makoto.V2.Host.os_x25519_shared, [b, b], b),
    (`Makoto.V2.Host.os_mlkem768_public, [b], b),
    (`Makoto.V2.Host.os_mlkem768_decap, [b, b], b),
    (`Makoto.V2.Host.os_chacha_seal, [b, b, b, i, b, i], b),
    (`Makoto.V2.Host.os_chacha_open, [b, b, b, i, b, i], b),
    (`Makoto.V2.Host.os_argon2id, [b, i, b, i, i, i], b),
    (`Makoto.V2.Host.os_bls_sign, [b, b, i, b, b], b)]
  for (name, args, result) in signatures do
    let some info := env.find? name | throwError "missing host observation {name}"
    let .opaqueInfo decl := info | throwError "expected a sealed observation {name}"
    let expected := args.foldr (fun arg rest => mkForall .anonymous .default arg rest) result
    if !decl.levelParams.isEmpty || decl.type != expected then
      throwError "unexpected signature of {name}"
    if info.isUnsafe || info.isPartial || !decl.value.isAppOf ``Inhabited.default then
      throwError "unexpected implementation of {name}"
    unless (← collectAxioms name).isEmpty do
      throwError "unexpected proof dependency of {name}"

example (image key other : List Int) (h : key = other) :
    Makoto.V2.Env.lookup image key = Makoto.V2.Env.lookup image other := by
  fail_if_success have h : Makoto.V2.Env.lookup image key = 0 := by rfl
  exact congrArg (Makoto.V2.Env.lookup image) h

example (key other : List Int) (h : key = other) :
    Makoto.V2.Host.os_x25519_public key = Makoto.V2.Host.os_x25519_public other := by
  fail_if_success have h : Makoto.V2.Host.os_x25519_public key = [] := by rfl
  exact congrArg Makoto.V2.Host.os_x25519_public h
