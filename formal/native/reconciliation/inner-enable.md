# SVE execution enablement and access traps

This [extension](enable_decisions/README.md) starts from the 64 execution targets
and 176 static calls in [the pattern-count packet](inner-effects.md).
The generated `EnableRows.lean` composes the body theorem with the
decision made by `CheckSVEEnabled`. It covers the original SVE, SME and
streaming checks, including the case where SME is present and SVE is
absent. The inner operation still requires the selected VL and a
corresponding call. The packet adds no new execution symbols.

## Decision and post-state

`NiuePay.InnerEnable.domain` proves that the projected check has a result
exactly when SVE or SME is present. When neither is present the model
reaches the original check's failed feature assertion. No operation
result is assigned to this case.

[InnerEnable.lean](InnerEnable.lean) distinguishes three results.

* Normal enablement leaves X, Z, P and NZCV unchanged at entry to
  the operation. The operation then performs its projected writes.
* The direct Undefined throw retains these registers and stops the
  operation. It can occur in the EL3 debug checks.
* An architectural access trap passes the selected exception class,
  target level, preferred return address, primary syndrome and zero
  vector offset to a shared exception transfer. The operation stops,
  preserving that transfer's actual result. The primary syndrome
  includes the five-bit conditional field for an FP access trap, and
  the three-bit selector for the two relevant SME traps. Rerouting an
  FP access trap to EL2 can select the uncategorized class.

For arbitrary common fields, state and exception transfer,
`NiuePay.InnerEnable.execute_site` derives the same final outcome from
both calls. This replaces the common result of `CheckSVEEnabled` in
the earlier effect theorem with specific field and runtime assumptions.
`Input` includes the four feature bits, EL and SM, CPACR_EL1, CPTR_EL2,
CPTR_EL3, HCR_EL2, SCR_EL3, EDSCR, the NS bit read via SCR_GEN,
the AArch32-at-EL2/3 query results, PC and the five bits returned by
`ConditionSyndrome`. The assertion and transfer prerequisites inside
exception entry must hold on a taken path. `Transfer` supplies the
exception tag and resulting register state on that path only.

## Evidence

The [native readers](enable_decisions/src/main.mkt) execute restricted Sail syntax and
generated C control flow independently. They enumerate all values of
each demanded field, preserving earlier reads of the same field.
They retain the first exception and check that nested C calls return
through the exception edges. Source initializers for `disabled` and
the discarded exception record cannot supply an uninitialized value.
The two 173-node decision graphs match after reducing identical
alternatives. `graph.json` stores their common nodes and both roots
for each calculation. Lean checks the resulting functions against each
other, relates field extraction by division to shifting and masking,
and proves the supported domain and site theorem.

| Calculation | Completed demand paths per language |
|---|---:|
| EL2Enabled | 5 |
| IsInHost | 18 |
| EL3SDDUndef | 126 |
| EL3SDDUndefPriority | 126 |
| CheckSVEEnabled and its nested calls | 1,871 |
| Total | 2,146 |

These counts reflect partial assignments, since a short-circuited
operand need never be read. The top-level calculation treats the
Boolean subresults as inputs before substituting their computed
functions. The pinned implementation-defined priority is false.
The [native boundary checks](enable_boundary/README.md) compare 17 field
getter bodies with Sail bit ranges, follow the EDSCR update and PC
selection, and check the initial exception class and main syndrome.

The ordinary and debug versions of `AArch64_TakeException` end in
`EndOfInstruction`. The ordinary early return follows the debug call.
The C check explores both directions of data tests with an abstract
pending-exception bit. Once the bit is set, the reader takes the
exception edge. It checks the exception constructor, copy and latch
write in `EndOfInstruction`. Only the exceptional return is reachable
in each of the two routines. This rules out normal continuation under
the contracts of the inner helpers. It does not prove every assertion,
termination of invoked helpers, or equivalence of every write made by
the exception machinery.

The [native matrix](enable_matrix/src/main.mkt) starts 24 isolated EL3
runs of the actual generated check. It covers every EZ, ESM and TFP
combination in each of three configurations, non-streaming, streaming
and halted non-streaming with SDD set. Six runs complete normally,
six throw Undefined and twelve take an architectural exception.
Each 32-byte little-endian record in `el3.bin` holds the SME feature,
exception discriminator, ESR_EL3 and resulting EL. The harness also
checks unchanged PC and PSTATE for normal and Undefined results. The
earlier effects packet tests each execution symbol with SVE disabled.

The raw readers, graph extraction and bindings remain trusted. The
proof assumes the declared architecture fields agree at the reads,
normal runtime and primitive behavior, and successful storage.
The architectural transfer is shared, including any effects of
unspecified exception-record fields. The projection does not prove
all exception register updates or complete Sail-to-C equivalence.

## Reproduce

Use `kamotsu` and `makotoc` built from this checkout on PATH. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

Use the same paths, Lean 4.30.0 tools and repaired Arm object as
[the effects replay](inner-effects.md). Set `effects` to its sealed
packet and `out` to a new directory.

```sh
ulimit -S -s 65520
python3.12 -OBS "$d/operand_proofs.py" --run-enable --packet "$packet" --arm "$arm" \
    --root "$root" --operands "$operands" --effects "$effects" \
    --object "$object" --gmp /opt/homebrew/opt/gmp --lean-bin "$leanbin" --out "$out"
python3.12 -OBS "$d/operand_proofs.py" --run-enable --packet "$packet" --arm "$arm" \
    --root "$root" --operands "$operands" --effects "$effects" --archive "$out"
```

The fresh run checks 138 declarations in seven modules with Lean and
`leanchecker`, including nine new declarations. Both modes rerun 15
negative controls covering changes to feature and access tests, trap
routing, syndrome patching, exit latches and returns. Offline replay
regenerates the projections, expected records and Lean sources, then
checks every archived file against the pinned report.
