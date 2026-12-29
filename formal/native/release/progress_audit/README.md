# Native execution bounds

Run [control_bounds.sh](../control_bounds.sh) from the repository root with
a linked ARM64 Norito library and its matching canonical Core. Use the
Kamotsu built from this checkout and the pinned Lean toolchain.

```sh
release=formal/native/release
sh "$release/progress_audit/test.sh"
sh "$release/control_bounds.sh" --image "$image" --core "$core" --out "$work/bounds"
sh "$release/control_bounds.sh" --image "$image" --core "$core" --out "$work/replay" \
    --replay "$work/bounds/bounds.json"
for mode in widths empty bulk; do
    sh "$release/control_bounds.sh" --mode "$mode" --image "$image" --core "$core" --out "$work/$mode"
done
sh "$release/control_bounds.sh" --mode prefix --image "$image" --core "$core" \
    --control "$work/bounds" --out "$work/prefix"
```

## Inputs and results

The [Makoto driver](src/linked.mkt) reconstructs the image reader’s
function ranges, unambiguous symbols, retained Core identifiers, Flow
imports and stack probes. It passes the empty Text routine to the
independent constructor observer for its loop count. The [shell
adapter](../control_bounds.sh) runs the selected tools and passes the
resulting bytes back to the driver for replay. The [projection](src/projection.mkt) selects the linked
instruction bytes for each generator. It requires full coverage of the
text section for the finite execution tables.

| Mode | Generator | Receipt |
| --- | --- | --- |
| bounds | [Local and transitive tables](../progress_goals/src/bounds.mkt) | bounds.json |
| widths | [Variable-width integers](../progress_goals/src/main.mkt) | progress.json |
| empty | [Text constructor](../progress_goals/src/main.mkt) | empty-progress.json |
| bulk | [Span and Text copies](../bulk_paths/README.md) | bulk-progress.json |
| prefix | [Compact prefix rank](../progress_goals/README.md#compact-prefix-rank) | prefix-control.json |

Lean and leanchecker replay the selected modules. The [receipt
checker](src/receipt.mkt) authenticates each report against the image
and the exact Lean source. For the prefix rank it checks the original
entry address and machine code digest and rejects duplicate entries. The
driver checks the axiom log before replaying the module with leanchecker.
For the finite tables the checker also verifies the
number of nodes, the local or transitive mode, and every reported pair of
entry address and instruction count against the Lean declarations. A
successful replay requires unchanged proof sources, identical Core and
image digests, and the same results. An earlier source fingerprint needs
the corresponding verifier revision.

## Independent observer

The [frame reader](../frame_open_physical.sh) separately regenerates the
transitive declarations with the [instruction observer](src/reference.mkt).
It decodes the ARM64 words itself and repeatedly propagates finite bounds
backwards until a pass adds no new costs. An unresolved cycle excludes
its callers. A forward pass then marks exactly the instructions reachable
from finite entry points. A call pays for both target and continuation,
even when these are the same instruction.

This observer shares the input observations with the generator. It
uses its own decoder, graph traversal and table printer. The byte-scan,
Text fixture and SHA observers also consume its successor lists. On image
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
all 11,288 successor lists and both sets of Lean declarations matched the
original observer byte for byte. The transitive declarations include
1,264 nodes from 46 finite entries. The local declarations include 4,633
nodes from 99 entries. See the [generator notes](../progress_goals/README.md)
for Core coverage and execution assumptions.

The observer accepts up to 64 MiB per input and text addresses below
4 GiB. Each propagation phase limits work to about 200 million node
visits. Exhaustion reports an error. The local fixture compares both
table implementations and exercises a cycle, a call into its own
continuation, the five input projections, wide diagnostic integers and twenty-eight rejections. It only
needs Kamotsu, jq, xxd and standard shell utilities.
