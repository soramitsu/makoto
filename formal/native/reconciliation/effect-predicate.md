# SVE predicate writes and condition flags

The [predicate qualification](vector_tables/src/main.mkt) adds 43 targets
to the [vector qualification](effect-vector.md). The target sets
are disjoint. The new sites cover all five supported vector lengths.

| Family | Targets | Static calls |
|---|---:|---:|
| Integer comparisons with an immediate | 10 | 50 |
| Integer comparisons with another vector | 6 | 30 |
| Integer comparisons with 64-bit elements | 10 | 50 |
| AND, BIC, EOR, NAND, NOR, ORN and ORR with and without flag writes | 14 | 70 |
| SEL, PFALSE and REV | 3 | 15 |
| Total | 43 | 215 |

The calls use 125 operand programs and 1,590 arguments. All are
complete in the ordinary operand table. The checker locates them
by global position across the 11,235 calls and checks that every
comparison uses one of EQ, NE, GE, GT, LT and LE. It reads the
enumeration order from both models. The branch order differs from
the enumeration order for LT and GT.

To test the [symbolic C evaluator](vector_reader/src/machine.mkt)
and the [reference events](vector_reader/src/expected.mkt) without the
ARM archive, run `sh formal/native/reconciliation/vector_reader/test.sh`
from the checkout with a current Kamotsu, `jq` and `shasum`. The synthetic
fixtures exercise 13 predicate transfers, including all 116 normal
paths and the access exception. They cover flag extraction, the
comparison tag order and invalidation of loop temporaries. The
archived counts below require the original model inputs.

## Scope of the proof

[PredicateEffect.lean](PredicateEffect.lean) models a predicate cell
at each element index. A wide comparison uses element `i * esize / 64`
of the wide source. An inactive cell becomes zero except for SEL,
which copies the corresponding bit of its second input. REV reverses
the order of whole predicate cells. All reads use the pre-state,
including when the destination is also the mask or an input.

The source and emitted projections agree for independent scratch
contents. For a flag write, N samples the first active result, Z
tests that all active results are zero, C negates the last active
result and V is zero. The scan uses the original governing mask.
The theorem `mask_empty` gives NZCV equal to `0110` for an empty mask.

The generated `PredicateEffectRows.lean` proves ordered label, operand
program, arity and return-mode checks. `PredicateEffectCompletion.lean`
instantiates [the caller proof](VectorEffectCompletion.lean) for these
bindings. Given a reached generated call, the [decoder entry premises](InnerEntry.lean),
a binding at that position, a shared access input and exception
transfer, and SVE or SME available, `NiuePay.PredicateEffect.reached`
gives the source hit and the actual argument vector on both sides.
Both executions produce the same enabled result or trap in the X, Z,
P and NZCV projection. The caller's pending-flag check and identity
cleanup retain the projected result.

The [readers](vector_reader/src/main.mkt) match Sail bodies against
closed templates and evaluate the repaired C separately over 9,495
flattened statements and 788 normal symbolic paths. They check the
access exception edge, conditional reads, comparisons, per-cell
update, flag extraction and destination write. C initializes the
otherwise undefined comparison default to false. The 215 calls exclude
that default. The raw model readers and their translation to Lean
remain trusted. As in the vector qualification, the statement assumes
valid argument domains, stable CurrentVL matching the argument, valid
primitive operations and widths, safe allocation and destruction,
and matching architectural observations. In particular `PredTest`,
predicate access, reversal and integer conversions must implement the
specified operations. `P_set` uses the permitted
`Unpredictable_SVEZEROUPPER = false` choice, retaining old high bits.
General exception entry and other effects outside this projection
remain separate obligations.

## Tests and replay

The [native driver](predicate_trials/README.md) invokes each target
in the repaired object. For each supported length and element size,
12 trials exercise mask patterns, aliases and register data. Comparisons
cover six relations and both signedness choices. These direct calls
can include parameters that the corresponding decoder never emits.
All 7,440 results match the independent Makoto calculation of the full
256-bit destination and NZCV. The driver also checks the other
predicate registers, Z registers, general registers, PC, SP_EL0,
the remaining PSTATE fields, vector length, pending flag and unit
return. A disabled run for each target agrees with the direct access
check, including syndrome `0x66000000`. These observations cover one
disabled configuration.

The 196 negative controls alter destinations, trap edges, flag writes,
comparison tags and relations, governing predicates or observed bytes.
Five false Lean propositions exercise logic, relations and flag scans.

Use the paths and stack setting in the [vector replay](effect-vector.md#replay).
The command takes that proof directory as an input. Use a new output
directory for the predicate qualification.

```sh
python3.12 -OBS "$d/effect_vector.py" --run-predicate --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --inner "$inner" --vector "$proofdir" \
  --object "$object" --gmp "$gmp" --lean-bin "$leanbin" --jobs 2 --out "$predicatedir"
```

For archive replay omit `--object`, `--gmp`, `--lean-bin` and `--jobs`
and replace `--out` with `--archive`. This reconstructs the projections,
bindings, sources and expected results and checks the entire archive
against its pinned report. Fresh replay runs the native trials, Lean
and `leanchecker`. The archive contains 93 modules and 701 audited
declarations, including the 90 parent modules.
