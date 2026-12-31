# Deferred SVE vector transfers

The [qualification](vector_tables/src/main.mkt) covers the 21 entries in
the `deferred` list of the [vector plan](effect_vectors/plan.json).
Together with the [vector proof](effect-vector.md) this accounts for all
302 targets selected by that single-loop filter.
The [predicate proof](effect-predicate.md) covers a disjoint family.

| Operation | Targets | Static calls | Arguments |
|---|---:|---:|---:|
| CLASTA and CLASTB | 2 | 10 | 60 |
| CPY, DUP and DUPQ | 4 | 20 | 95 |
| PMOV to a vector | 4 | 20 | 100 |
| SDIV, UDIV and reversed forms | 4 | 20 | 120 |
| SXTH, SXTW, UXTH and UXTW | 4 | 20 | 140 |
| URECPE and URSQRTE | 2 | 10 | 50 |
| XAR | 1 | 20 | 100 |
| Total | 21 | 120 | 665 |

## Proof and remaining assumptions

Run `sh formal/native/reconciliation/vector_reader/test.sh` from the
checkout with a current Kamotsu, `jq` and `shasum` to test the
[closed Sail templates](vector_reader/Remaining.json) and 13 synthetic
C transfers without the ARM packet. The fixtures cover 428 flattened
statements and 46 symbolic paths. These include both move forms, the
conditional stack pointer read, reversed division and the rotation
assertion. The full archive results below require the original models.

The [readers](vector_reader/src/main.mkt) compare each complete Sail
body and pattern with a closed template. They independently trace the
generated C across the exception exit and 84 normal symbolic paths
from 3,288 flattened statements. Checks include the zero-denominator
branch, argument order of real division, extension and rotation
assertions, stack pointer selection, conditional reads, segment
addresses and bit updates. The byte PMOV body elides the zero test.
The reader requires a singleton immediate domain and literal zero at
all five call sites.

[RemainingEffect.lean](RemainingEffect.lean) compares source lane
values and generated temporary writes, allowing different initial
scratch contents. `insert_eq` proves the effect of the increasing
bit writes in PMOV, including the unchanged bits outside the range.
`active` proves the mask has at least one active element whenever an
in-range active lane reads a conditional source. Signed division uses
truncation toward zero with an explicit zero-divisor branch. `enough`
bounds the search for the reciprocal square-root estimate. Reads
through a V register select the low bits of the corresponding Z
register. A separate input supplies the active stack pointer for
scalar reads selecting register 31.

[RemainingEffectCompletion.lean](RemainingEffectCompletion.lean) proves
`NiuePay.RemainingEffect.reached`. Given the generated call, decoder
entry premises, binding at that index and domain premise, the source
reaches the same call with the same operand program and arguments.
Given a common enable input with SVE or SME available, exception-entry
function and stack pointer, both projected executions agree on the
trap or normal result in X, Z, P and NZCV. Cleanup preserves this
projection and the checked pending flag. As in the vector proof, the
result uses a permitted Sail choice retaining the old upper bits.

The [range checker](ordinary_ranges/src/main.mkt) generates proofs over
the actual operand programs. The 120 calls reference 100 distinct
programs. The domain premise has three levels of support.

* For 75 ordinary calls, [`certified`](RemainingBound.lean) and
  `automatically` establish the domain for any register input. The
  kernel checks each program and its correspondence with the ordered
  bindings. [`domain`](RemainingRanges.lean) connects the proof to
  `OperandSites.evaluate`.
* For the 20 extension calls, `certified` uses an additional size
  condition. The field in bits 23–22 must be at least 2 for the
  halfword form or 3 for the word form. The reader checks the Sail
  undefined-instruction exits and constants. The [extension proof](effect-extension.md)
  derives this condition from reaching the call in the decoder.
* For the five DUPQ and 20 XAR calls, [RemainingSelectors.lean](RemainingSelectors.lean)
  evaluates the actual local-write traces `t7` and `t8` on all 32
  segment keys, and `t3` with `shape21` on the 120 non-reserved
  rotation keys. It checks the segment lane index and the positive
  rotation bound. These finite checks set the other input bits to
  zero. The reader checks the program references. The [selector proof](effect-selectors.md)
  connects these keys to arbitrary reached operands.

The readers and their translation to the projected operations remain
trusted. The result assumes valid typed operands and register indices,
matching architectural reads, stable CurrentVL, correct predicate
and register access, exact conversions, valid storage and the indicated
primitive semantics. These include exact real quotient truncation,
reciprocal estimates, reversal of operand order where specified,
rotation and replication. The proof does not derive these contracts
from the runtime, allocator or GMP implementation. Exception entry,
effects beyond this state projection and instruction fetch require
separate proofs.

## Tests

To compare the range proof generator with the original module digest,
run `sh formal/native/reconciliation/ordinary_ranges/test.sh` from the
repository root with jq, shasum and matching Kamotsu and makotoc binaries.
The fixture exercises both extension widths, four move proofs and all
five vector lengths. The generator handles the 75 ordinary and 20
extension positions. The 25 selector positions use a separate proof.

The [native harness](predicate_trials/README.md) compares 4,800 enabled
executions with a separate Makoto calculation. It checks the full
2,048-bit destination, remaining vector and predicate registers,
general registers, PC, SP_EL0, PSTATE, vector length, return and
pending flag. The samples include stack pointer selection, source and
destination aliases, signed division overflow, zero divisors and every
nine-bit input prefix of both estimate operations. The square-root
reference uses integer square root. The trial matrix covers direct
callee inputs, including some a particular decoder cannot produce.
Invalid extension widths are excluded from execution. The negative
proof controls reject an out-of-range extension and negative rotation.

All 21 disabled targets agree with the direct access check on the
observed trap and syndrome `0x66000000` in one configuration.
The checker rejects 102 changed projections or result records and
eight false Lean claims.

## Replay

Use the paths and stack setting from the [vector replay](effect-vector.md#replay)
and its proof directory. Choose a new output directory.

```sh
sh "$d/effect_vector.sh" --run-remaining --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --inner "$inner" --vector "$proofdir" \
  --object "$object" --gmp "$gmp" --lean-bin "$leanbin" --jobs 2 --out "$remainingdir"
```

To replay an existing archive, omit `--object`, `--gmp`, `--lean-bin`
and `--jobs` and use `--archive "$remainingdir"` in place of `--out`.
The archive includes 97 Lean modules and 717 audited declarations.
Archive checking rebuilds the projections, bindings, source texts,
driver and expected values against the pinned report. Fresh checking
runs the native driver, Lean and `leanchecker`.
