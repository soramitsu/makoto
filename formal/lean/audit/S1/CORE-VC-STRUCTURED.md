# Verification conditions in the unit entry

The [structured replay theorem](CoreVCStructuredReceipt.lean) takes one
successful check of the original Core, Ofuda, named certificates and
Prelude bytes with a qualified arithmetic kernel. It establishes a
unique terminal frame for `main::main` and proves the contracts of
every private procedure on all admitted inputs. It applies to any
table accepted by this checker. The caller may use mutable scalar
locals, conditional branches, assertions, checked arithmetic, ranked
loops and calls with preconditions.

## How the caller is checked

The [generator](CoreVCStructuredEntry.lean) visits the original function
table in order. At the declared entry index it requires a parameterless
unit procedure with a final unit return and no effects or contracts of
its own. It generates the entry obligations from the preceding statements
starting with an empty path. It checks every private procedure even if
the entry never calls it. Admission of an invocation requires the right
arity, a well-typed argument frame and true preconditions.

`Structured.Replay.sound` gives the original ordered obligations,
the [identity checks](CORE-VC-IDENTITY.md), successful arithmetic
replay and validity of the entire inventory. `Structured.sound` uses
this validity to construct a terminating execution. It proves that
the terminal state realizes the symbolic output path. The syntax
bound for generation is 32. The proof supplies a sufficient execution
budget and establishes the same result at all larger budgets.

The [recorder](CoreVCStructuredTrace.lean) follows each conditional
choice, loop head and loop body. It records every direct invocation by
the entry in order, with target, arguments, terminal callee frame and
result. [Verified.answered](CoreVCStructuredCalls.lean) proves that
every successful trace in either interpreter, at any budget, consists
of admitted calls that meet their postconditions. One interpreter checks
admission dynamically. The other runs without this check. Both agree
on the final frame and the complete list of direct calls. The
[full trace theorem](CoreVCMixedStructuredTrace.lean) adds all nested
invocations through the [unbounded evaluation relation](CORE-VC-MIXED.md).

## Measured cases

Each program defines `step(x: u8)`, requiring `x > 0` and returning
`x - 1`. The two releases below have kernel-checked acceptance proofs,
concrete final slots and direct call traces, and a proof of
`FullTrace.Complete`. The reductions use syntax budget 32 and execution
budget 12. Uniqueness transfers the observations to every successful run.

| Program | Core bytes | Ofuda bytes | Goals | Witness bytes | Matrices | Signed rows |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Branch | 5,441 | 4,037 | 4 | 1,079 | 5 | 12 |
| Loop | 5,313 | 4,656 | 6 | 1,698 | 7 | 53 |

Branch has a call in each arm. Both preconditions are checked. It takes
the first arm and records `step(9) = 8`. Its terminal slots are
`[9, 8, 1, 8, none]`, where `none` is the untouched temporary in the
other arm. Loop starts at 9, calls `step` on each value down through 1
and ends with slots `[0, 0, 0]`. The entry contributes invariant entry,
preservation, termination and call precondition obligations.

Two changed programs have kernel-checked counterexamples. FalseCall
requires `x > 9` at the reached call on 9. Stall copies the loop value
back to itself. The native compiler refused exactly
`main::main#s4.precondition.1` and `main::main#s1.termination.1`,
respectively. For each of these Core byte sequences, the generated
`rejected` theorem rules out acceptance for every ledger, certificate
set, Prelude and qualified kernel.

The [Lean interpreter controls](CoreVCStructuredExercise.lean) include
four more releases. Join passes a local written by both arms. First
places the entry before the callee. Math adds one to the result.
Else takes the second arm and calls `step(1)`. Across all six releases
the interpreter replayed 25 receipts, accepted both file orders and
rejected 54 changes. These include missing, extra, substituted, damaged
and duplicate evidence, malformed Core, a different well-formed Core
inside the supported fragment, a damaged Ofuda and a changed Prelude.
Both interpreters matched the expected slots and 14 direct invocations.

## Reproduce

Set `packet` to the extracted `qualification-sail-20261221` directory.
Run from the matching source checkout with Lean 4.30.0 and its
`leanchecker` on the search path. Set `KAMOTSU` to a compiler built from
the checkout to build the Makoto audit tools.

```sh
s1=formal/lean/audit/S1
result="$packet/s1/structured"
work=$(mktemp -d)
if [ "$(uname)" = Darwin ]; then ulimit -S -s 32768; fi
nice -n 12 bash "$s1/corevc_structured.sh" \
  --bundle "$result/bundle" --jobs 2 --report "$work/structured.json"
cmp "$work/structured.json" "$result/structured.json"
```

The [driver](corevc_structured.sh) builds 249 modules from source in
fresh directories and runs `leanchecker` on each. Generated objects
are private to each table. The report records all source hashes, the
49 structured and generated module logs, and the interpreter results.
The two dependency audits check 348 and 434 theorem declarations,
respectively, with shared declarations counted in both. Only
`propext`, `Quot.sound` and `Classical.choice` are permitted.

To check the saved report and regenerate its input and source hashes
without running Lean, use

```sh
bash "$s1/corevc_structured.sh" --bundle "$result/bundle" \
  --check-report "$result/structured.json"
```

The SHA-256 of the canonical report is
`f9190d9f0612d104c82115dab18124afb973c21c15094e2bd6b68007ad78f400`.
For optional production reproduction, add `--native-tools DIR` to
either command. The directory must contain the exact `kamotsu`,
`observe` and `harness` executables pinned in the [archive reader](../../../native/s1_archive/src/joined.mkt). This repeats
the ordinary and locked native releases, independent verification,
Core and goal observations, trace comparisons and both failed builds
in private workspaces with Lean hidden.

## Native tool identities

The packet omits the three build executables. Their Apple ARM64
SHA-256 values are pinned separately from the proof report.

| Relative path under `DIR` | SHA-256 |
| --- | --- |
| `kamotsu` | `397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3` |
| `harness` | `1220c484d8caa4f12ca9ef2a532d71cf099b7448460c4d3e6f7e9f15138c8cbd` |
| `observe` | `cfd30c1073c8d266aab94b52d31535387f16a8790cc91974e371c0b1ccb2c914` |

The compiler and test executable match the [field audit](../NativeProof/FIELD-SLICES.md).
The test is [native_proof::audit::export](../../../../crates/kamotsu/src/native_proof/audit.rs).
The pinned `observe` was built from the Rust observer of that revision. The
current [observer](observers/production.mkt) reads the Makoto modules. The
[build helper](production/operations.sh) builds it with the compiler that
`MAKOTO_SEED` names. The pin refuses it, as it refuses every other candidate.
To build candidates from a frozen checkout with its own target directory,
run the following from its root. A different toolchain, checkout path or
source revision can change binary identities. The native comparison
refuses different tools before running them.

```sh
export CARGO_TARGET_DIR="$(mktemp -d)"
export CARGO_BUILD_JOBS=2 RUSTUP_TOOLCHAIN=1.94.1
tools=$(mktemp -d)
cargo build --release --locked --offline -p kamotsu --bin kamotsu
harness=$(cargo test --release --locked --offline -p kamotsu --lib --no-run \
  --message-format=json-render-diagnostics | jq -ser '
    [.[] | select(.target.kind == ["lib"] and .target.name == "kamotsu" and .executable) | .executable]
    | if length == 1 then .[0] else error("missing unique kamotsu harness") end')
install -m 0555 "$CARGO_TARGET_DIR/release/kamotsu" "$tools/kamotsu"
install -m 0555 "$harness" "$tools/harness"
bash "$s1/production.sh" compile production "$tools/observe" 0
bash "$s1/corevc_structured.sh" --bundle "$result/bundle" \
  --check-report "$result/structured.json" --native-tools "$tools"
```

## Remaining limits

The releases remain at S0. These results concern the independent
scalar Core reader, generator and execution semantics. Establishing
their correspondence with the production frontend, Ukehi and
runtime is still open. The fragment excludes general reference and
ownership operations, host effects, exceptional exits and task
interleavings. Unsupported syntax and exhausted checker bounds
leave an obligation unproved.
