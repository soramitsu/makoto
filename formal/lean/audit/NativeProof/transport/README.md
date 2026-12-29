# Checking captured table operations

The [native reader](src/main.mkt) generates 25 Lean inputs for the System,
Reuse and Fresh runs. It packs each recorded line as a little-endian natural
with a high marker byte. Newlines, CRLF pairs and trailing zero bytes are
significant. The three allocation layouts keep separate snapshots and proof
namespaces. Only Reuse supplies a slab address and its extra stdio operation.

The [payload reader](src/payload.mkt) binds the original key and value bytes
to their allocation serials, the 35 table calls to their four buckets, and
the ownership ledger to all 36 cleanup prefixes. The independent
[lifetime observer](../payload_trace/src/main.mkt) verifies that schedule before
the reader receives the files. The native reader checks the structure,
unsigned numeric bounds and the distinction between absent and empty data.
Its output is an input to the Lean and leanchecker stages.

Run the transport tests from `formal/lean` with Kamotsu on PATH.

```sh
bash audit/NativeProof/transport/test.sh
bash audit/NativeProof/transport/test.sh --history DIR
```

The first command checks the encoded bytes for all 15 streams, all three
operation counts and rejected process inputs. The second also takes
`table_cases.json` and `payload_owners.json` from a history directory. It
compares three digests measured from the original independent generators,
checks the corresponding Lean files if present, and uses jq to construct
seven invalid inputs. It only writes to a temporary directory.

To generate a new history and run the full proof chain, choose a fresh
directory after building the Lean modules. The native driver runs the
C harness and checks the generated proof inputs with Lean and leanchecker.

```sh
lake env bash audit/NativeProof/kvstore_controls.sh --lean --export-history DIR
```

The [capture adapter](../arena_capture.sh) stages raw outputs once for
the [transfer driver](../capture_proofs.sh). The
[payload driver](../payload_audit.sh) stages the exact independently
validated byte strings. Both invoke [transport.sh](../transport.sh).
The top-level audit shares one checked binary between them.
