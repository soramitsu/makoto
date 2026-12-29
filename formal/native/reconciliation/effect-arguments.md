# Integer arguments used by narrowed expressions

The [argument qualification](binding_tables/README.md) checks the complete
`formals.json` request list from the conversion range pass. It covers
721 positions on 662 ordered call sites using 216 operand programs.
The site number, program index and argument position are zero-based.

| Formal | Positions | Inclusive interval |
|---|---:|---:|
| `elements` | 639 | 0–65,535 |
| `regs` | 40 | 0–65,535 |
| `datasize` | 22 | 1–2,048 |
| `position` | 6 | 0–65,535 |
| `containers` | 5 | 0–65,535 |
| `elements_per_container` | 5 | 0–65,535 |
| `pairs` | 4 | 0–65,535 |

## Theorems and assumptions

[`NiuePay.EffectArgumentBounds.bounded`](EffectArgumentBounds.lean)
takes an entry of `ArgumentRows.claims`, the corresponding entry of
`OrderedSites.rows` and a successful `OperandSites.evaluate`. It
proves that the indicated position in the actual invocation contains
an integer in the indicated inclusive interval, for either evaluator.
`NiuePay.EffectArgumentBounds.reached` starts from the generated
decoder reaching a call and its ordinary decoder entry premises.
It produces the invocation for both evaluators and proves the
interval for every requested position at that site.

The [input generator](binding_tables/src/main.mkt) instantiates 38
different formulas. One formula occurs with two parameter names,
giving 39 pairs of name and formula. The [index proof](EffectArgumentIndex.lean)
checks the complete correspondence of site and program numbers with
the parent's 11,235 sites and 4,817 programs, including the formula at
the indicated position. The [value proof](EffectArguments.lean) follows
the ordered call and its installed local histories.

* For 485 scalar expressions, the proof uses the existing typed
  interval of each scalar term. The number conversion returns that
  term's integer value.
* For 168 ordinary slots, the bounds follow from constants, a
  bounded unsigned field and the two alternatives of each branch.
* For 36 assigned locals, the selected value is one of the trace's
  writes. The value checker accepts the required constants and a
  division of 64 by a positive scaled element size.
* The 32 occurrences of `unknownInt` use the existing
  `ExecutionHelpers.emittedChoice`. It chooses zero for the source
  integer, matching the generated value. These are 16 `regs` and
  16 `elements` arguments. The interval need not hold for every
  unspecified source choice.

The raw model projection, correspondence between formal names and
source argument positions, and conversion request list remain trusted.
This proof establishes input intervals. A separate arithmetic proof
must use them to bound each subsequent conversion or operation.

## Replay

Use the [selector qualification](effect-selectors.md#replay) and the
range pass directory containing `formals.json`. From the repository
root use the Lean 4.30.0 binary directory and a new output directory.

```sh
ulimit -S -s 65520
d=formal/native/reconciliation
python3.12 -OBS "$d/operand_proofs.py" --run-arguments --selectors "$selectorsdir" \
  --ranges "$rangesdir" --lean-bin "$leanbin" --jobs 2 --out "$argumentsdir"
```

For archive checking omit `--lean-bin` and `--jobs` and use
`--archive "$argumentsdir"` in place of `--out`. The checker pins the
exact request bytes and selector report, regenerates the claims and
proof inputs, tests four changes to the request identity and checks
the archive against its report. Fresh checking also runs Lean and
`leanchecker` and verifies eight false claims are rejected. The packet
contains 108 modules and 774 audited declarations, including the 104
parent modules.
