# Source-bound Saniwa evidence

Use the [public command](../verify.sh) from the repository root. Set
`KAMOTSU` to a compiler built from this checkout for building the reader.
Pass the verifier matching the source release separately.

```sh
sh formal/native/saniwa/evidence_bundle/test.sh
sh formal/native/saniwa/verify.sh replay --spans --image "$IMAGE" --core "$CORE" \
    --ofuda "$OFUDA" --evidence "$BUNDLE" --kamotsu "$VERIFIER" --package "$PACKAGE"
```

Use `produce` with a destination for `--evidence` to create a bundle. The
command publishes it by rename after all checks pass. Use `--policy FILE`
and `--reviews DIR` together for detached source approvals. With no family
flag, the command selects scalar functions. The other choices are
`--guards`, `--widths`, `--loops`, `--padding`, `--tails`, `--spans` and
`--crc-step`. Transfer qualification also needs the checked writer and
uses the [transfer replay](../span_checks/README.md).

The [source reader](src/source.mkt) allows removal of one terminal LF
from Core. It checks the library name and kind, Core identity, proof
count, assumptions and empty capability lists. Kamotsu then reconstructs
the source obligations and verifies the frozen certificate and evidence.
The [launcher](../native_evidence.sh) derives each native goal again, and
the [Saniwa program](../linked_proofs/main.mkt) replays the selected proof
objects against them in both modes. [build.sh](../linked_proofs/build.sh)
compiles it with `makoto-seed` from `target/toolchain`, or from the directory
in `MAKOTO_TOOLS`, and keeps it below `target/linked-proofs`. The
[bundle reader](src/bundle.mkt) binds the accepted bytes to the
image, Core and Ofuda and emits the sorted entry names. Its summary alone
does not check the Lean proof terms.

The [low-level command](../native_evidence.sh) is for callers that already
verified the matching source. It takes `FAMILY IMAGE CORE OFUDA NEW_WORK`
and optionally a previous bundle for replay. It writes the merged verifier
log and the exact bundle to the fresh directory. A failed verifier
produces no summary. The [launcher](../verify.sh) selects the
[goal readers](../native_entries/README.md), [mutation checks](../counterexamples/README.md)
and [span replay](../span_checks/README.md).
