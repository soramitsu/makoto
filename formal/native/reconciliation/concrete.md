# Armv9.4-A execution from typed Sail and the repaired C object

The [previous inventory](integrated.md) left 2,090 targets with general
projection evidence. The [new comparison](concrete_replay.sh) uses the
Sail 0.19 AST interpreter on the original Arm sources. A
[supplement](concrete_supplement.sh) runs the same independent endpoint
comparison on the other 483 targets. All 2,573 have two direct entry
trials each. The C build is the [joint policy candidate](constraint_guards/README.md)
with both runtime repairs and its explicit choices for constrained behavior.

## Measured executions

| Source group | Targets | Normal returns | Exceptions | Recorded helper requests |
| --- | ---: | ---: | ---: | ---: |
| AArch32 | 403 | 756 | 50 | 5,762 |
| AArch64 base | 321 | 598 | 44 | 4,011 |
| SVE | 811 | 1,536 | 86 | 23,965 |
| SME | 555 | 1,110 | 0 | 36,598 |
| Earlier families | 483 | 966 | 0 | Separate endpoint comparison |
| Total | 2,573 | 4,966 | 180 | 70,336 |

The 180 exceptional outcomes comprise 112 `Error_ExceptionTaken`,
50 `Error_Undefined` and 18 `Error_Unpredictable`. Of the 2,573 targets,
2,526 have a normal return in at least one trial. The other 47 are
listed under `independent.exception_only` in `replay/report.json`. The
top-level `targets.csv` retains the decoder site counts and has a pair
of outcomes for each symbol. `independent_calls` counts dynamic calls in
the Sail interpreter. `helper_replay_calls` counts observed helper
requests in the separate C traces. A blank entry means that this second
comparison was outside the supplemental test.

### Inputs and endpoint

The [case builder](concrete_abi/src/main.mkt) chooses one argument list per
target and two initial register states. It exercises active and empty
predicates, different vectors, flags and general registers. Most SVE and
SME entries use 128-bit vectors. Twenty-two entries use 512 bits to
clear minimum-size guards. The [type check](typed_calls/src/main.mkt)
reconstructs literals from the actual C argument logs and supplies
the source `val` declarations, enums and prelude to `sail --just-check`.
The negative files independently violate a vector-length constraint,
register bound, lane size, matrix dimension and operand width. The
supplement repeats the vector-length control. The two states use the
same arguments. The validity of a direct call does not imply that a
particular instruction encoding can reach it.

The [native driver](concrete_trace.c) uses a fork per invocation from
a single initialized parent. An [independent link](concrete_abi/src/display.mkt)
calls each original symbol twice in the pinned object. Any failed process,
assertion, non-unit normal return, inconsistent duplicate or changed
observation fails qualification. The [initial register reader](initial_bank/README.md)
executes the same assignment prefix in fresh children. It exports 1,329
registers for each of ten initialization modes and checks both GIC option
registers are `None`. The interpreter reverses the storage order for
descending Sail vectors. Missing input register reads fail the test.

[Whole-body execution](concrete_bank.ml) starts with those inputs. It
executes the typed functions and their callees without consulting C
helper replies. The Sail 0.19 target supplies undefined real zero,
rational negation and integer powers, including the million-bit infinity
sentinel used by Arm floating point. It supplies the selected
`Constraint_FAULT` result for `Unpredictable_LS64UNSUPPORTED` and an
initially empty, little-endian byte RAM for the memory callbacks. The
two independent suites executed 168,006,559 interpreter steps in total.
The runner compares the exception kind, branch flag, PC, SP_EL0,
R0 through R30, PSTATE, FPSR, Z, P, ZA and ZT0, plus the directly
observed registers selected for the body. For TSTATE the direct
observation consists of Rt, depth and nPC. The reference data only
enter the comparison after the execution stops. Six negative controls
alter an input operand, a terminal kind or a final register.

A [second runtime link](ram_trials/src/runtime.mkt) records every external RAM
byte access. It reproduces the entire direct endpoint log. The Sail
interpreter separately emits the ordered byte operations with addresses
and values. Matching was exact across all cases. There were 3,878 reads
and 4,788 writes in 513 cases, all in the first suite. Every read
returned zero. There were 1,121 nonzero writes. The [RAM proof](concrete_ram.md)
checks the byte loops on arbitrary initial memory and replays the
recorded events, including their order.

### Intermediate comparisons

For the 2,090 targets the [C generator](concrete_abi/src/display.mkt) appends copies
of the original bodies to the complete policy model. It redirects
direct helper calls to wrappers. They record each request, invoke the
original implementation and record its result or fault. It compares
entry and exit with the unchanged functions in the same build and with
the independently linked original object. The [width reader](concrete_abi/src/widths.mkt)
recovers 167 fixed-width inputs across 135 helper signatures. In the
measured runs 5,409 such operands cross a `uint64_t` interface.

The [Sail replay](concrete_sail.ml) requires a matching name, typed
operands and register observation before accepting each reply. For
the authenticated load, the compiler replaces `X_read(31,64)` with a
constant. Sail executes the register read, including its assertions.
The comparison checks the result as an argument of the authentication
helper. This pass consumes the recorded replies. The preceding
whole-body comparison supplies the independent check on the endpoint.

The traces reached 320 of 432 helper names, including 128 exceptional
helper exits. The 112 unused names are in `replay/report.json`.
The runner rejected 2,097 mutations covering operands, helper names,
a reply, omissions, duplication, extra data, exceptions, final state
and a value-preserving bit-width change.

[Trace transfer](ConcreteInteraction.lean) proves that a successful
replay transfers a run between stateful, related helper implementations.
[Context equivalence](ConcreteContexts.lean) characterizes agreement by
all bounded experiments with partial hosts, including pending queries
and divergent executions. The proof is parametric over the two body
semantics. Instantiating it for the full source and C requires proving
the relation at every reachable request and reply history. Samples
discharge no such universal premise. See the [integer proof](concrete_scalar.md)
and [packed-vector proof](concrete-vector.md) for additional families.

## Reproduction

The portable check authenticates the individual logs, regenerates
sources, probes, case inputs, controls and inventories and checks the
recorded comparisons. Use the original reader for the frozen packet.
The [current reader](packets/README.md) builds the Makoto checker locally
and requires matching source hashes. Set `KAMOTSU` to an absolute path
to a Kamotsu built from this checkout. Run the offline fixtures for the
[ABI](concrete_abi/README.md), [Sail declarations](typed_calls/README.md),
[RAM recorder](ram_trials/README.md) and [initial state](initial_bank/README.md)
without the large packet.

The [event reader](concrete_events/README.md) checks the direct and
instrumented traces and builds the control stream. It reconstructs the
main and typed-argument reports for both live and recorded data. The
[host](concrete_replay.py) still invokes the C, Sail and Lean producers.

The [supplemental checker](concrete_runs/README.md) selects the 483
remaining targets, checks each pair of terminal observations and compares
966 Sail verdicts with the C log. The host supplies the generated drivers,
typed calls, bank requests and independent executions. The same Makoto
checker reconstructs the inventory and report in both modes.

```sh
q=target/services-02
root="$q/qualification-concrete-20261222"
d=formal/native/reconciliation
sh "$d/initial_bank/test.sh"
sh "$d/concrete_runs/test.sh"
sh "$d/concrete_events/test.sh"
python3.12 -OBS "$d/semantics_packet.py" --stage concrete "$root" --jobs 3
```

For fresh execution on the tested Apple silicon configuration use the
[original build instructions](integrated.md), GMP, Clang, Lean 4.30.0
and a Sail 0.19.0 OCaml switch with `ocamlfind`, `libsail` and the Sail
plugins. Set `switch` to its installation prefix, `z3` to the solver
executable and `leanbin` to the directory containing both Lean tools.
The optional `--memo` file is the pinned solver cache from the earlier
build. Omit it for a fresh solver cache. Both commands reparse,
typecheck, rewrite and interpret the full source.

```sh
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
joint="$q/qualification-integrated-20261222"
effects="$q/qualification-effects-20261221"
work=$(mktemp -d)
set -- --packet "$packet" --arm "$arm" --effects "$effects" --joint "$joint" \
  --build "$q/armv9-policy-20261222" --gmp /opt/homebrew/opt/gmp \
  --switch "$switch" --z3 "$z3" --memo "$root/z3_problems"
PYTHON=python3.12 sh "$d/concrete_replay.sh" "$@" --out "$work/replay"
PYTHON=python3.12 sh "$d/concrete_supplement.sh" "$@" \
  --replay "$work/replay" --out "$work/supplement"
PYTHON=python3.12 sh "$d/concrete_replay.sh" --run-arguments --packet "$packet" --arm "$arm" \
  --switch "$switch" --z3 "$z3" --replay "$work/replay" --out "$work/arguments"
python3.12 -OBS "$d/operand_proofs.py" --interaction --lean-bin "$leanbin" --out "$work/interaction"
PYTHON=python3.12 sh "$d/concrete_replay.sh" --run-ram --memory "$work/replay/c-memory.txt" \
  --lean-bin "$leanbin" --out "$work/ram"
```

## Assurance boundary

These trials exercise execution functions directly. They do not
enumerate the 11,235 decoder sites or all source values, exception
paths, helper choices or observable machine states. They share the
initial register images and selected environment behavior. The observer
covers the stated registers, exception tags and byte RAM. Other system
registers, physical allocation tags, internal allocations, GMP, resource
failures, device behavior, loader transitions and transient state remain
outside this endpoint. The raw source readers, interpreter target,
toolchains, native ABI and log comparison are trusted for the trials.
No installed compiler, runtime or release profile changes.
