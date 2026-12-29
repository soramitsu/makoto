# Scratch storage in the reached generated C bodies

[body_scratch.py](body_scratch.py) checks the generated C temporaries
used by 62 decoders and 35 execution routines. It regenerates the
[body observations](decode_bodies.py) from the pinned Sail and C,
authenticates both the body source bundle and the observations, and
compares the branch count for each distinct execution request.

## Reproduction

Use the Python environment and source paths in the
[adder audit](carry-body.md#reproduction), with `bundle` set to the
directory containing the authenticated `trajectory.json`. Run from
the repository root with Kamotsu built from this checkout on `PATH`
or selected via `KAMOTSU`. Choose a new output file.

```sh
d=formal/native/reconciliation
work=$(mktemp -d)
"$py" -OB "$d/body_scratch.py" --bundle "$bundle/trajectory.json" \
  --sail "$src/instrs64.sail" --snapshot "$snapshot" \
  --controls --out "$work/scratch.json"
```

The original run with controls produced SHA-256
`4c8d5a49784be4e9a9a973f5bfb133c69cebb3fb8e77cca7a6f43a72a86964cc`.
Each path digest records the routine, site or request, choice sequence
for symbolic branches and the ordered statement indices. The decoder
counts include one pass at each of the 971 sites. Execution counts
use 808 distinct requests, expanded to 1,455 normal branch paths.
The path enumeration can include mutually inconsistent choices. These
counts describe the audit workload and do not count dynamic visits in
the 20,069,979-step trajectory.

To exercise the three native stages independently with Kamotsu and jq,
run these checks from the repository root.

```sh
d=formal/native/reconciliation
sh "$d/scratch_layout/test.sh"
sh "$d/scratch_programs/test.sh"
sh "$d/scratch_paths/test.sh"
```

The fixtures compare reference outputs, exercise the joint coverage
thresholds with synthetic paths and reject 15 layout changes, 22 program
changes and 17 altered histories and inventories. During migration the
native stages matched the Python readers on a separate instruction
sample. Its 62 decoders and 35 execution routines had identical layouts,
typed accesses, counters and path digests over 242 decoder traces and
5,905 execution paths. The comparison covered all eleven changes to C
statements below, along with 199 layout, 382 program and 343 path variants.
Reproducing the published digest still requires the authenticated 971-site
bundle. The sample selects different decoders.

## Checked properties

The [layout checker](scratch_layout/src/main.mkt) checks the declarations and complete startup and shutdown
bodies against the original model. The 97 functions own 1,194
`sail_int` and 489 `lbits` globals. Each managed cell has one static
`RECREATE` site, a startup `CREATE` and a shutdown `KILL` in reverse
declaration order. The audit checks the corresponding direct calls in
`model_init` and `model_fini`. It scans the entire generated C file
to detect references to these names outside their
respective functions and lifetime code. Eight further global names are
shadowed by local access-descriptor or FPCR structs. The reader checks
their declared types and scopes separately.

The [decoder](decode_programs/src/paths.mkt) and [execution](execute_bodies.py) readers
choose the branches. The [typed reader](scratch_programs/src/main.mkt)
associates each parsed C
statement with its managed reads, output writes, lifetime actions and
nested calls. The [lifetime checker](scratch_paths/src/main.mkt)
replays them in the order of the decoder’s statement
trace or each execution reader fetch, including on loop iterations.
For a changed decoder the diagnostic trace includes the failing access.
The scratch audit checks that access, then rejects any incomplete trace.
Every invocation starts with
the prior scratch values unavailable. The first write to a global
requires a reset. Any read requires a value written since the latest
reset or a managed argument borrowed for the duration of the call.
An explicit `UNDEFINED(lbits)` is a storage initialization and does
not establish a deterministic bit value.

| Checked events | Decoder sites | Execution paths |
| --- | ---: | ---: |
| Distinct managed globals touched | 670 | 716 |
| Resets | 10,750 | 50,351 |
| Value writes | 10,780 | 53,564 |
| Value reads | 10,945 | 57,635 |
| Local managed tuple creations | 30 | 152 |
| Local managed tuple retirements | 30 | 152 |

Each local managed tuple is declared, created, populated and retired
before normal return. Decoder tuples hold the two bit masks. Execution
tuples hold [AddWithCarry results](carry-body.md). The decoder calls
supply 101 managed argument occurrences to 11 formal parameters. The
execution paths read borrowed cells 450 times. The audit rejects output
addresses into those formals and scratch identifiers shared across the
selected functions.

The reader checks helper operand positions against a [table of managed
types](scratch_programs/signatures.json).
Four helpers update their first source in place on reached
paths. These require contracts that permit the destination to alias
that operand and preserve the value needed by the computation.

| Helper | In-place updates |
| --- | ---: |
| `zElem_set` | 2,360 |
| `max_int` | 22 |
| `not_bits` | 8 |
| `add_int` | 7 |

Eleven changes to actual C statements exercise missing or mistyped
resets, a read before initialization, missing and duplicate creates and
kills, a read after retirement, a write to a borrowed parameter,
a second overlapping element argument and a changed shadow type.

## Boundary

This is an executable Makoto and Python audit of named cells and the normal
control paths under the restricted readers. It trusts the C extraction,
helper signatures and value contracts. It assumes successful setup,
allocation, copies and teardown, separate backing storage for distinct
objects, no pointer escape through external helpers, and no concurrent
or reentrant use. The audit does not prove those assumptions, the
runtime implementations, exception paths, pointer provenance or
physical allocation lifetimes. The [entry allocation
audit](heap-prefix.md) measures a different boundary.
