# Linked call ranks

Run `sh formal/native/release/call_rank/test.sh` with Kamotsu from this
checkout for a two-function fixture. It checks a recursive call, text
boundaries, a Darwin stub, source and bundle identities, and changed
evidence. The optional last argument selects the historical optimized
Norito library with SHA-256
`7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d`.
That extra check compares the original definitions and all 100 Saniwa
batches. Other builds have their own image digest and batch count.

The [Flow worker](../../flow.sh) accepts
`--image FILE --output VIEW --call-rank emit|branches|mutations`.
It checks the Darwin stubs and probes with its own decoder. In branch
mode it computes a stack depth for each unconditional branch. The view
uses the following fields.

| Field | Contents |
| --- | --- |
| segment, text | Address, file offset and byte length of the text segment and instruction section |
| functions | Ordered entry address, file offset and instruction length for each function |
| imports | Pairs of stub address and dynamic symbol, in stub order |
| probes | Sorted addresses of stack probe call instructions |
| bindings | Loader address, symbol, ordinal and addend |
| depths | Pairs of branch address and stack depth, in instruction order |

The [Makoto projection](src/projection.mkt) checks the file ranges and
independently derives the address of each bound pointer from the original
instruction words. The [rank checker](src/main.mkt) derives transfers,
rejects cycles, assigns each routine a rank and packs groups of up to
16 little-endian instructions. Balanced lookup expressions and
eight-chunk batches preserve the verifier's original base. The checker
reads up to 64 MiB per input, 4,096 routines and 4,096 linkage records
with text addresses below 4 GiB.

```sh
sh formal/native/release/call_graph.sh --emit library.dylib
sh formal/native/release/call_graph.sh --branches library.dylib
sh formal/native/release/call_graph.sh --mutations library.dylib
sh formal/native/release/call_graph.sh library.dylib evidence
sh formal/native/release/call_graph.sh library.dylib replay \
    --replay evidence/call-graph.a2.json \
    --expect-sources "$(jq -r .verification_sources_sha256 evidence/report.json)"
```

Production and replay run the first command in a second process to
derive the goals. The [Saniwa
program](../../saniwa/linked_proofs/main.mkt) then makes or replays the
proofs. The two standalone controls run Lean and leanchecker on the
branch correspondence and seven word or slot changes. Both production
and replay run those controls after Saniwa checks the serialized proofs.
The [receipt checker](src/receipt.mkt) compares the source snapshots,
the image identity in its result and the bundle, the object count and
the common verifier base before publishing a report. The source digest
covers the launcher, Makoto checkers, Flow worker, proof templates and
every file that the Saniwa program was built from. Reproducing a
historical source digest requires the corresponding source revision.
