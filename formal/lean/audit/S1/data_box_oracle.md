# S1 one-frame fallible box allocation

[Chapter 09](../../../../kotowari/09-services.md) refers to the allocation
oracle in [Chapter 03 §6.4](../../../../kotowari/03-core.md).
[Chapter 01 §8.9](../../../../kotowari/01-language.md) specifies the two
outcomes of `box_try_new(x)`. A successful request returns `Some(b)` with
`*b = x`. Refusal returns `None` and drops the argument, including any
nested owners. Both outcomes consume one oracle response.

## Proved rule

All theorems below are in `Makoto.S1.Raw.Full.BoxOracle`.
[The engine](DataBoxOracle.lean) uses the existing `Heap.run` with an
arbitrary `Nat → Bool` oracle and an arbitrary initial cursor. `drawn`
establishes `Heap.Post` and the concrete value and owner transition.
`lawful` proves the inventory and control obligations of `Full.Engine`.

[The call rule](DataBoxOracleStep.lean) accepts a direct Core call with
a destination, a single value operand and no ghost arguments. The callee
must be a bodyless `@builtin` with the `Heap.BoxTryNew` tag, an admissible
nonlinear payload type, the corresponding `Option<Box<T>>` return type
and the allocation effect. The caller must declare that effect. `checked`
uses `Static.operand` and `Calls.deliver` to prove that evaluating the
operand and writing the result preserve `Static.Models`. `progresses`
proves the exact destination value and retirement change, and a single
step of the raw cursor within budget.

[The run proof](DataBoxOracleRun.lean) accepts any number of consecutive
allocation calls at the start of a body, then a continuation accepted
by `Static.block` with no fallthrough or escaping jumps. It can branch on
the returned option, unbox a value or return a box. `advance` composes the
rule with the existing one-frame proof. [The entry theorem](DataBoxOracleEntry.lean)
`fromBytes` starts from successful `Raw.decodeAll`, function lookup, body
checking and the usual `Full.init`. For every oracle, cursor, budget and
fuel, success implies `Full.Correct`. Rejection is limited to budget
exhaustion or a named language fault such as overflow or bounds failure.
Allocation refusal itself is an ordinary result.

The initial store supplies distinct logical names above every argument
identity. There is one available name per top-level statement, enough
even if every request succeeds. Each successful request uses one name.
[The ownership theorem](DataBoxOracleOwners.lean) `owners` removes the unused
names from the accounting. On return the live result has the declared type,
the local store holds no owners and the returned and retired owner lists
together have no duplicates. They are a permutation of the argument owners
and the fresh prefix issued for exactly the successful draws.

The result concerns one activation. Allocation in loop or branch bodies,
ordinary call frames, `vec_try_reserve`, shared storage, tasks, allocation
cost and physical addresses remain outside this rule. The data checker
does not validate generated intrinsic contracts. The usual Core validation
boundary still applies. This extends the Lean audit only. It supplies no
certificate replay rule, proof of Rust correspondence, or qualification
of the Windows allocator.

## Reproduce

Use the Lean 4.30.0 toolchain and a built `target/makoto/bin/makotoc`.
Run from the repository root. A matching [package proof directory](data_package.md)
can be reused by setting `S1_CACHE` to its absolute path.

```sh
set -eu
audit="$PWD/formal/lean/audit/S1"
compiler="$PWD/target/makoto/bin/makotoc"
work=$(mktemp -d)
if [ -z "${S1_CACHE:-}" ]; then
  S1_CACHE="$work/cache"
  sh "$audit/data_package.sh" --work "$S1_CACHE" --jobs 2
fi
cd "$work"
export LEAN_PATH="$work:$S1_CACHE"
cp "$audit"/DataBoxOracle*.lean .
for name in DataBoxOracle DataBoxOracleStep DataBoxOracleRun DataBoxOracleEntry DataBoxOracleOwners; do
  lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
  leanchecker "$name"
done
{
  cat <<'LEAN'
import Lean
import DataBoxOracleOwners
open Lean
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  for mod in #[`DataBoxOracle, `DataBoxOracleStep, `DataBoxOracleRun, `DataBoxOracleEntry, `DataBoxOracleOwners] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[i]? | throwError "missing declarations for {mod}"
    let before := checked.size
    for decl in data.constants do
      match decl with
      | .axiomInfo a => throwError "unexpected assumption {a.name} in {mod}"
      | .thmInfo t =>
        for dep in ← collectAxioms t.name do
          unless allowed.contains dep do throwError "{t.name} depends on {dep}"
        checked := checked.push t.name
      | _ => pure ()
    if checked.size == before then throwError "no theorems in {mod}"
  for key in #[
LEAN
  for name in DataBoxOracle DataBoxOracleStep DataBoxOracleRun DataBoxOracleEntry DataBoxOracleOwners; do
    sed -n 's/^theorem \([^ :({]*\).*/    `Makoto.S1.Raw.Full.BoxOracle.\1,/p' "$name.lean"
  done | sed '$s/,$//'
  cat <<'LEAN'
    ] do
    unless checked.contains key do throwError "missing conclusion {key}"
  logInfo m!"Audited {checked.size} theorem declarations."
LEAN
} > BoxAudit.lean
lean -j1 -s131072 -DwarningAsError=true BoxAudit.lean
mkdir -p sample/src
cat >sample/Kamotsu.toml <<'TOML'
[package]
name = "boxoracle"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"


[capabilities]
alloc = true
TOML
cat >sample/src/main.mkt <<'MKT'
fn make(x: u8) -> Option<Box<u8>> uses alloc {
    box_try_new(x)
}

fn nest(x: Box<u8>) -> Option<Box<Box<u8>>> uses alloc {
    box_try_new(x)
}

fn main() -> u8 { 0 }

fn twice(x: u8) -> Option<Box<Option<Box<u8>>>> uses alloc {
    box_try_new(box_try_new(x))
}

fn inspect(x: u8) -> u8 uses alloc {
    match box_try_new(x) {
        Some(b) => *b,
        None => 77,
    }
}
MKT
"$compiler" emit-core "$PWD/sample" > sample.txt
python3 - <<'PY'
from pathlib import Path
Path("box.json").write_bytes(Path("sample.txt").read_bytes().removesuffix(b"\n"))
PY
lean -j1 -s131072 -DwarningAsError=true --run DataBoxOracleCases.lean box.json
```

The five modules passed `leanchecker` and the dependency audit covered
136 theorem declarations. [The controls](DataBoxOracleCases.lean) exercised
ten complete runs, including every pair of responses for `twice`, a
nonzero starting cursor, transfer or retirement of a nested owner and
both arms of `inspect`. Eleven malformed caller or intrinsic variants,
two bad inputs and five exhausted resource cases were rejected.
