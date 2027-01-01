# Arm execution call arguments and conditional entry

The repaired Arm v9.4-A C file has 11,235 surviving direct execution
calls in 3,909 decoder bodies. The [site table](ordered_sites/src/main.mkt)
indexes every position of every such call. There are 2,573 execution
targets. A unit dummy counts as a position. Statically present calls
include paths that may be unreachable.

| Value proof | Positions | Scope |
|---|---:|---|
| [Base](execution-operands.md) | 68,406 | Direct fields, constants, slices, conversions, elementary tests |
| [Dimensions](execution-dimensions.md) | 195 | SME length and element size |
| [Last writes](execution-writes.md) | 2,810 | Predicates and the active store at each use |
| [Scalar expressions](scalar_forms/README.md) | 2,666 | Typed arithmetic, aliases, bits, comparisons, replication |
| [Dedicated helpers](execution-helpers.md) | 372 | 270 deterministic results and 102 specified choices |
| Total | **74,449** | **11,235 complete rows** |

The last three families fill the previous 5,848 open positions in 2,901
calls to 711 targets. [The inventory](operand_inventory/src/main.mkt) reads the earlier
`other` coordinates, subtracts the dimension proofs and retains the decoder,
zero-based call ordinal and zero-based position. [Composition](operand_catalog/README.md)
checks the three coordinate lists against that complement. Repeated
programs remain separate in the call index. The 4,651 earlier row shapes
yield 4,817 distinct programs including local read histories. Pairing the
program with the outer condition yields 4,821 distinct combinations.
The generated `OrderedSites.lean` checks all 11,235 indices against the
actual program count and counts 1,078 conditional sites.

Before constructing the ordered table, the [entry checker](ordered_sites/src/main.mkt)
matches 34 carry replies and 550 table replies to disjoint write positions.
It checks the order of the 811 conditional bindings and compares all 46
local reads with their multiplicities. The five vector reads must select
the unique scalar shape containing `simd_imm`. The [fixture](ordered_sites/entry.jq)
uses two decoders to exercise both gate states for all three families.
Run `sh formal/native/reconciliation/ordered_sites/test.sh` for the
independent table digests and changed-input checks.

## Precise statement

[OperandSites.both](OperandSites.lean) gives the same successful outcome
from the two projected evaluators for every site and common projected
register state satisfying `atCall`. A failed outer condition yields
`skip` without hypotheses on the operands. For a passing condition or
an unconditional decoder, the theorem describes the selected static
call **if the inner path reaches it normally**. The result includes the
length and order of the argument values. The predicates require usable
read histories, valid immediate domains, successful relevant helper
results, a valid architecture mode at IT reads and representable
operations as specified by the value models. An assertion or throw
inside the true branch is outside this call-entry conclusion.

[OperandEntry.complete](OperandEntry.lean) specializes the
[ordered call proof](OperandClosure.lean) to the actual paired helper
tables. [OperandPlan](OperandPlan.lean) installs the per-decoder local
read histories. Every position has a typed constructor. The base
constructor rejects `Slot.other`. The interpreter computes the two
assignments and selected ordinals independently. The
[partial reply check](DefinedReplies.lean) requires the replies used
in predicates, active values and widths to exist. Changing the
totalization of missing replies cannot change a supported write or
a supported local read. The nested SIMD expansion has its own normal
result premise at the five sites that use it. The site theorem uses
the source-level choice that corresponds to the emitted result for
unspecified values. It does not identify all Sail choices with one
another.

This is an argument-value and outer-condition theorem. The Python
readers, syntax projections and program-to-coordinate assignment
remain trusted. The model assumes the matching state at the reads,
valid C storage and conversions, and the mathematical contracts of
the Sail runtime and GMP. It does not prove general control-flow
correspondence, the callee effects, exceptions, allocation, or either
compiler correct. The [original optimized translation](../../../docs/native-proof-tasks.md#arm64-dispatch-and-counterexamples-on-2026-12-21)
has reachable counterexamples. The current C input is the private
repair with SHA-256 `296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76`.

## The scalar computations

[The Makoto input reader](scalar_bindings/README.md) rechecks the fields
and ABI, follows
named and anonymous producers, and reconstructs 576 multiple-write
locals. There are 1,154 reads in 1,035 argument positions. All 68 early
reads of `wback` are in `tagchecked`. The available prefix there contains
one event. [The selection proof](OperandClosure.lean) shows that the
index used in the two-alternative expression is zero even if the
eventual argument sees a later store. The coverage checks compare
multiplicity as well as names and arguments. Run `sh scalar_bindings/test.sh`
from this directory for the standalone binding fixtures.

[The renderer](scalar_forms/src/render.mkt) makes 201 typed expressions for 1,875
calls in 1,261 decoders. Each expression pairs a source value with a
partial target operation and proves that the latter returns that value.
The [integer rules](ScalarValues.lean) check narrowing, positive divisors,
signed subtraction and shifts. The [word rules](ScalarWords.lean)
relate slices, masks, bit packing, the descending sign-fill loop and
repeated concatenation to `BitVec` operations. The [scan proof](ScalarScan.lean)
covers every four-bit and five-bit argument including zero.
[The guard reader](scalar_forms/src/guards.mkt) checks 40 throwing branches against
the generated exception exit. The [domain proof](ScalarChecked.lean)
connects passing and rejection to the narrow input domain.

| Immediate prerequisite | Positions |
|---|---:|
| None of these three checks | 2,539 |
| `immh` nonzero before highest-set-bit index | 99 |
| Lowest set bit of `imm5` at most three | 26 |
| `imm3H` nonzero before division | 2 |

The scalar table records 23 top-level undefined initializers separately.
The chosen results are 19 zero words and four false Booleans. Nested
initializers include 66 memory operations and 23 high register bits.
These counts refer to syntax. Some initializers are overwritten before
use. There are 24 IT reads. The [scalar trials](scalar-trials.md) cover
31,857 outputs including every valid instruction-set and IT input in
the tested projection. The asserted invalid A64 cases are excluded.

## Writes and outer conditions

Of the 2,810 direct last-write positions, 1,564 require no external
reply or condition, 662 use the condition alone and 584 use additional
replies. The [helper reply check](execution-replies.md) covers 550 and
the [carry check](execution-carry.md) covers 34. Both use the actual
typed write tables. The [arithmetic check](execution-write-arithmetic.md)
covers all 4,840 alternatives for the 1,378 integer positions. These
are refinements of the earlier counts. The five nested vector reads
are part of the scalar family.

[The conditional entry reader](condition_entry/README.md) checks every
outer Sail and repaired C gate, the getter, the call to `ConditionHolds`,
the false return, and the nesting of the execution calls inside the
true block. It maps 39 local names and two labels bijectively for
the [condition interpreter](condition_programs/src/main.mkt). [EntryCondition](EntryCondition.lean)
uses the four-bit stored condition and NZCV at the read. It makes no
claim that fetch produced the architecturally intended condition.
There are 1,022 such decoders, 433 targets and 5,547 arguments across
1,078 calls. Of these calls, 404 use a gated write or local, and 674
still need the condition even though their argument programs contain
neither. The state passed to the evaluators includes the condition
independently of the operand index.

Lean evaluates both condition programs on all 256 pairs. The native
driver checks the getter and both predicates on those pairs. For all
112 false pairs it also calls each guarded decoder once with zero fields
or unit. These 114,464 runs check the normal unit result, exception flag,
NZCV, stored condition, PC, R0, R1 and branch-taken flag. The driver does
not run the true branch of those decoders or observe every state cell.

## Reproduction

Use `kamotsu` and `makotoc` built from this checkout on PATH. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

Run the following Bash commands from the repository root. Set `base` to
the directory containing the three extracted parent qualification
directories. Set `leanbin` to the Lean 4.30.0 bin directory and `gmp` to
the LP64 GMP prefix. The [pinned object build](register-access.md)
requires the matching Apple ARM64 toolchain. For the fresh native
checks use a local build of the repaired object. For a read-only
archived check use the archive reader below instead.

```bash
set -e
ulimit -S -s 65520
work=$(mktemp -d)
d=formal/native/reconciliation
packet="$base/qualification-sail-20261221"
arm="$base/qualification-dispatch-20261221/arm64"
prior="$base/qualification-retry-20261221"
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh "$d/register_objects.sh" --packet "$packet" --arm "$arm" \
  --gmp "$gmp" --out "$work/objects"
native=(--object "$work/objects/fixed/armv9.o" --gmp "$gmp")
common=(--packet "$packet" --arm "$arm" --root "$prior" --lean-bin "$leanbin")
check_operands() {
  local output="$1" script="$2"
  shift 2
  python3.12 -OBS "$d/$script.py" "${common[@]}" --out "$work/$output" "$@"
}
check_operands scalar operand_proofs --run-scalar
check_operands writes operand_proofs --run-writes
check_operands helpers operand_proofs --run-helpers "${native[@]}"
check_operands trials operand_proofs --run-trials "${native[@]}"
check_operands condition operand_proofs --run-condition --writes "$work/writes" "${native[@]}"
check_operands carry operand_proofs --run-carry --writes "$work/writes" "${native[@]}"
check_operands replies operand_proofs --run-replies --writes "$work/writes"
check_operands arithmetic operand_proofs --run-arithmetic \
  --writes "$work/writes" --replies "$work/replies"
families=(--scalar "$work/scalar" --writes "$work/writes")
check_operands closure operand_proofs --run-closure "${families[@]}" --helpers "$work/helpers"
parts=(--closure "$work/closure" --condition "$work/condition" "${families[@]}")
check_operands entry operand_proofs --run-entry "${parts[@]}" \
  --carry "$work/carry" --replies "$work/replies"
check_operands sites operand_proofs --run-sites "${parts[@]}" --entry "$work/entry"
```

The final proof builds the 28 modules in a fresh directory with
`leanchecker` and checks 258 declaration dependencies. Earlier counts
include shared modules. The expected SHA-256 for `sites/report.json` is
`e209eb26f9432344d8b1d84de75146cfbd655f07910de52a778f5699a2699c85`.
For historical replay use the reader listed in the packet README.
For the [current checker](packets/README.md), set `root` to an extracted
operand packet matching this checkout.

```sh
python3.12 -OBS formal/native/reconciliation/semantics_packet.py --stage operands "$root" --jobs 2
```
