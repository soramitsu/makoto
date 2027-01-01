# AArch64 branch operands

The [reader](src/main.mkt) reconstructs the two Lean branch programs for
each reached argument list. It also writes the coordinated mutation
theorems and the input record consumed by [branch_archive](../branch_archive/README.md).

## Reproduce

From the checkout root, prepare a self-hosted driver once and use it for
the four packages. The portable shell checks need jq and shasum.

```sh
d=formal/native/reconciliation
work=$(mktemp -d)
export MAKOTO_DRIVER="$work/driver"
sh formal/native/toolchain.sh --prepare snapshot "$MAKOTO_DRIVER"
for p in sail_snapshot branch_archive operand_checks branch_terms
do
    sh "$d/$p/test.sh"
done
```

The branch reader test also accepts a compiled executable as its first
argument. Its saved observations cover twelve expressions, eight guarded
control stack (GCS) profiles, and two independent event templates.
The test checks two altered transcripts and 32 refusals.

The solver runs need Z3 5.5.0 and a Kamotsu built from this checkout, or
`BODY_EXECUTION` with an executable of [body_execution](../body_execution/README.md).
The second command needs the original pinned source and compressed
model. The [synthetic schedule](fixtures/schedule.json) exercises all
five routines without the correspondence archive.

```sh
sh "$d/branch_operands.sh" --controls
MAKOTO_TEST_SAIL_SOURCE="$new/instrs64.sail" MAKOTO_TEST_SAIL_SNAPSHOT="$snapshot" \
    sh "$d/branch_terms/test.sh"
```

## Evidence and limits

* [sources](src/sources.mkt) checks the generated function inventory and
  locates five pairs after the snapshot reader verifies the compressed
  bytes, generated model and adapter header. [agenda](src/agenda.mkt)
  checks all ten definition digests and the sorted request inventory
  before issuing mutations. The regenerated model path supplies its own
  already extracted pairs and uses only the unmodified requests.
* [body_execution](../body_execution/README.md) is the independent symbolic
  execution and Z3 binding. It records unsimplified expression trees and
  the shared solver nodes of each path. [program](src/program.mkt) checks
  the use of PC, register replies, Boolean inputs, bit widths and masks.
  [slots](src/slots.mkt) separately reads the shared graph for the scalar
  mask and return-type extension. An unsupported difference fails closed.
  [gcs](src/gcs.mkt) checks feature queries, active events and fault exits.
* The port matched the previous reader's two Lean modules, input metadata
  and GCS outcomes on 116 synthetic sites, 111 requests and 196 paths per
  side. All 111 event templates matched saved outputs of the generic
  [effect reader](../effect_terms/src/main.mkt). The 35 edits cover
  27 GCS failures, four coordinated changes with unchanged event
  templates and four rejected operand projections. The schedule test
  compares the original module and metadata digests and checks the Z3
  version against the running observer separately.

The schedule does not establish instruction decoding or Lean replay of
the historical correspondence. See the [archive commands](../branch-operands.md#reproduce)
for the full proof dependencies.
