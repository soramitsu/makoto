# Sail decoder arguments

Use Kamotsu built from this checkout. The portable fixtures use jq and
include both generated C layouts, reordered arguments and malformed rows.

```sh
d=formal/native/reconciliation
sh "$d/sail_arguments/test.sh"
sh "$d/decoder_controls/test.sh"
```

For the pinned input checks, first prepare the [grouped ARM64
environment](../grouped-arm64.md#reproduction).

```sh
MAKOTO_TEST_SAIL_SOURCE="$sail" MAKOTO_TEST_SAIL_SNAPSHOT="$work/armv9.c.gz" \
  sh "$d/sail_correspondence.sh" --controls
```

The host checks the source and compressed model identities, then runs
[project.sh](project.sh) in a private directory. The Sail clauses and
generated C case bodies are read separately. The [mask
reader](../sail_masks/src) supplies the source tags. The [graph
reader](../hidden_graph/src) derives the guard masks from C tokens.
The [decoder controls](../decoder_controls/README.md) check the two
ordered tables and write one Lean module per group. The independent
translation and proof remain in [SailFields](../SailFields.lean).

There are 1,036 clauses, including 37 exceptions. The controls compare
5,761 arguments, exercise 55 fragment edits and reject 39 bad inventories.
Two injected local bindings can also fail the initial clause scan. The
fragment checks isolate those edits using the original masks so they
exercise the argument parser itself.

The internal modes `--inputs` and `--proof-inputs` take the source, snapshot
and a site list. They also check the sibling `v8_base.sail`. Both return a
JSON array of module sources, a projection and a report. The body reader
uses the tables, calls and exception tags in the projection. The step
replay receives the ordered theorem requests instead. The host must run
Lean and check its output to establish the proofs.

`sh project_test.sh` checks the host of the projection. It replaces each of
its 33 program calls in turn by a program that fails or prints nothing.

For this port the original snapshot was available. The new C layout was
exercised by converting copies of all six groups to the Sail 0.19 layout.
The proof packet comparison used synthetic sites. Repeating these checks
on the original regenerated C and recorded site list remains open.

## Dispatch storage

`slots DIALECT MODEL TABLES` reads the complete C translation unit and
a JSON object of ordered decoder rows. Use 0 for the snapshot or 1 for
the newer layout. Only the first item in each row supplies the tag.
The [storage reader](src/storage.mkt) derives the two scratch cells from
the physical clause. It checks contiguous declarations, forward creation,
reverse destruction, unconditional model hooks and global reference counts.
[Numbered byte spans](../../../../std/byte_fields.spec.mkt) allow scanning
the full emission without constructing a token list for unrelated functions.

The comparison against the earlier reader matched all 34,953 bytes of
a 1,036-row test report from a reconstructed C translation unit. Reduced
copies in both dialects matched on ten successes and 54 refusals, including
all four diagnostics required by branch replay. The [handler reader](../sail_handlers/README.md)
checks the assignment of the real tags and the exported Lean inputs.
