# Narrowing to a machine integer

The [conversion reader](effect_bounds/src/main.mkt) accounts for 16,850 distinct
`CONVERT_OF(mach_int, sail_int)` expressions in the 2,509 execution
bodies outside the count family. There are 2,146 bodies with these
conversions. The reader counts the raw spellings, the parsed nodes
and their identities during symbolic evaluation. Loop guards are
also checked at the cutoff, giving 16,854 visits. There are 502
distinct interval trees. The separate widening direction has 71,576
raw sites.

## What is checked

[EffectRanges.lean](EffectRanges.lean) defines a mathematical evaluation
relation over interval trees. Each integer leaf occurrence has its
own value in its recorded interval. Different choices of the same
input can be overapproximated independently. Addition, subtraction,
multiplication, division, remainder, minimum, maximum, magnitude,
branch choice and loop indices propagate the intervals. The proof
checks both signs of a product, requires a positive divisor and
requires nonnegative dividends for quotient bounds. An index must
occur in the actual projected loop's sequence. A guarded value has
to satisfy its strict comparison.

The generated `EffectRangeRows.converted` uses the kernel's check of
all trees. For every related evaluation the mathematical result
round-trips through a signed 64-bit word. The reader associates each
conversion visit with its tree in `ranges/operands.json`. Two controls
remove the predecessor comparison in TBLQ and TBXQ. In both cases the
sum of the segment base and an unrestricted unsigned index then
fails the range check. Five false Lean claims exercise overflow and
invalid bounds.

The proof uses the following facts about the inputs.

* Finite scalar bounds come from the checked signature table. For
  seven parameter names without such a range, the [caller proof](effect-arguments.md)
  checks 721 positions across 662 sites, 216 operand programs and 38
  formulas. It derives the intervals at the reached call. The 32 uses
  of unknown integers retain the earlier zero choice.
* The signed and unsigned bitvector bounds follow from the width
  under the producer contracts. These cover slices, elements,
  saturation, reads and the signed 64-bit MOPS counts. The two BS
  fields are checked against the four-bit register declarations.
  The shift and power lemmas cover the three-bit left shift, four-bit
  right shift and powers indexed by a four-bit word.
* Helper results must obey their contracts. In particular, the last
  active element is between −1 and 255 and the positive power-of-two
  ceiling for an argument from 1 through 1,024 is at most 1,024.
* For SPLICE, the counter starts at zero and advances by zero or one.
  The tag cursor starts with a four-bit field and advances by one.
  The REV byte cursors advance or retreat by eight within nested
  loops. The reader checks the recurrences used to form the bounds.
  The counter lemma bounds every prefix under the step contract.

The translation from the raw operands into this relation remains
trusted. In particular, the proof requires that the actual evaluations
use the identified widths, guards, recurrence variables and primitive
contracts. It does not verify the reader, every C intermediate
operation, loop termination, arbitrary other uses of machine integers
or the implementation of GMP.

## Local checks

Run `sh formal/native/reconciliation/effect_bounds/test.sh` with Kamotsu
built from this checkout. Eight synthetic targets exercise 75 visits and
32 interval trees. The fixtures check both weakened guards and 21 open
diagnostics against the original reader. Eighteen malformed inputs must
fail without emitting partial tables. A second synthetic fixture exercises
the release thresholds with 16,850 sites, 16,854 visits and 721 producer
positions. It reproduces the previous reader's guard bytes, operand tables
and report counts and rejects thirteen changes. This fixture has eleven
interval trees. The production archive remains a separate replay.

The `inventory` mode reads pinned Sail files and raw C definitions. It
checks both register declarations and counts narrowing spellings. The
[host](effect_graph.py) counts parsed call sites separately and checks
object identity before serializing the trace. The `bounds` mode takes
the projected traces, normalized and archived bodies, conversion visits,
predecessor conditions and ordered call labels. It assigns interval tree
numbers in first-use order and records any unsupported operand in
`missing`.

The graph host's `--run-ranges` command sends the `terms-c` projections
directly to [`audit`](effect_bounds/src/receipt.mkt). This mode checks the
raw, parsed and visited counts before inferring intervals. It requires
two guard controls, 721 producer positions from 662 call sites, 2,146
narrowing targets and 16,854 visits. Any entry in `missing` prevents
publication. Guard keys follow numeric visit order. The host uses the
[proof plan](effect_bounds/proof.json) to check both archive identities
and replay the five refutations.

The [integer intervals](../../../std/integer_interval.spec.mkt) use
mathematical integers and closed endpoints. The conversion trial reader
retains its own arithmetic for evaluating the emitted interval trees.

## LP64 check

The [native driver](conversion_trials/README.md) checks the bodies
of the two Sail conversions and links the pinned library and repaired
Arm object. It checks `int64_t` and `long` limits. Decimal GMP inputs
pass through `mpz_get_si` and back through `mpz_set_si`. The independent
expected record uses mathematical integers. The input set contains
all 148 distinct endpoints, neighboring values, powers of two with
both signs and their neighbors. All 606 in-range values round-tripped.
Nine controls outside the signed range did not. No out-of-range
result is used as a supported conversion.

## Replay

Use the [execution program setup](execution-programs.md#reproduction)
through the runtime check. The range command is part of that sequence.
Set `object` to the repaired Arm object and `gmp` to the LP64 GMP prefix.

```bash
python3.12 -OBS "$d/effect_graph.py" --conversion --packet "$packet" \
  --ranges "$out/ranges" --object "$object" --gmp "$gmp" --out "$out/conversions"
```

For an archived comparison, substitute `--archive "$out/conversions"`
for the arguments beginning at `--object`. This mode checks the saved
answers and the driver without linking or executing native code.
