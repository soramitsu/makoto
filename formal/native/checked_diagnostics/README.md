# Checked diagnostic replay

The [driver](../faults/checked_image.sh) checks a fresh Darwin ARM64
library against an earlier image and its independently pinned proof.
Use a Kamotsu built from this checkout for the readers. Supply the
emitter and source package for the archived **checked** library.

```sh
sh formal/native/faults/checked_image.sh \
  --baseline "$original" --candidate "$candidate" \
  --reference-faults "$reference/diagnostics.json" \
  --reference-faults-sha256 "$trusted_hash" \
  --inputs "$inputs" --package "$norito" --compiler "$emitter" \
  --faults "$replay/diagnostics.json" --out "$work"
```

Each library directory contains `build.json` and `library.dylib`.
The inputs are `core` (the emitter's original bytes), `artifact`,
`ofuda` and `source-replay.jsonl`. The source replay must already
have passed the corresponding independent verifier. Use trusted
local archives for both proofs and keep them immutable during replay.
The launcher uses the pinned Lean toolchain, leanchecker, the macOS
command line tools and jq. Omitting `--faults` invokes the existing
[diagnostic verifier](../faults/verify.sh) to generate new evidence
and stores it in the resulting proof directory.

1. The [receipt checker](src/receipt.mkt) compares the two builds,
   their Core and the source certificates. The linked-library driver
   must reproduce the submitted Core, checked binary and build record.
   The [loader comparison](../release/loadable_image.sh) checks the
   instruction bytes, stubs, signatures and loadability.
2. Both reports must agree on the source correspondence, all 103
   diagnostic blocks and all 83 source sites. The [module reader](../release/module_identity/)
   checks the transitive Lean source and object pairs. Reusing a separate
   replay checks its identity. Generating fresh evidence also reruns
   the original proofs.
3. [Status controls](src/status.mkt) compare each instruction window
   with its public theorem, change one status and generate three new
   claims per block. Lean and leanchecker check the resulting module.
   These edited images are never loaded.
4. [Call checks](src/rotation.mkt) verify both rotate declarations and
   check stdout, stderr and process status for counts 1, width and 0.
   The [Darwin bridge](call.c) performs one call per process on the
   freshly rebuilt library.

A completed run publishes `checked-image.json` and its unique archive.
The driver hash covers the launcher, manifest, sorted Makoto sources,
call launcher and C bridge in that order. The proof applies to this
checked image and the stated ABI assumptions. Darwin I/O and process
exit remain external effects. Later layouts with a shared diagnostic
helper require separate qualification.

Run `sh formal/native/checked_diagnostics/test.sh` with jq, xxd and
shasum on any supported host. The portable test uses synthetic words
and process observations. Only the Darwin run invokes dyld and replays
the generated Lean module.
