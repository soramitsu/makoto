# Binding native coverage to the linked packages

From the repository root, select a Kamotsu built from the reviewed
checkout. Use one executable for all three reports and their comparison.
Set `MAKOTO_SEED` to the verified compiler or use the default
`target/toolchain/makoto-seed`.

```sh
k=$(command -v kamotsu)
out=$(mktemp -d)
"$k" --package std/text proof-coverage --report "$out/text.json"
"$k" --package std/collections proof-coverage --report "$out/collections.json"
"$k" --package examples/0.2/kvstore proof-coverage --report "$out/kvstore.json"
KAMOTSU="$k" bash formal/lean/audit/NativeProof/linked_library_coverage.sh \
    --kamotsu "$k" --text "$out/text.json" --collections "$out/collections.json" \
    --kvstore "$out/kvstore.json" --report-controls --remaining "$out/remaining.tsv"
```

The [store observer](../production/linked_store.mkt) checks every
statement for embedded NUL bytes before writing the delimited stream.
Its marker search splits the candidate positions and checks the left
half first. This preserves the earliest match without rechecking every
earlier position at every byte. On the same macOS arm64 host and checked
text Core, the observer took 0.08 seconds compared with 5.76 seconds
for the earlier loop. All 299,762 output bytes, diagnostics and exit
status matched across the 206 statements.

The linked service job builds the front end, C emitter, store observer
and execution observer once in its private directory. It records their
hashes and reuses the read-only executables. Each audit still generates
its own Core, statements and mutation results.

The [schema reader](../evidence_schema/README.md) supplies the accepted
translation names by checking the definitions and the dispatch in
`toolchain/nativeproof`. The coverage reader orders the supplied paths by source filename, assigns
their package roles and recomputes the source tree and base from the files,
producer version and Ukehi inventory. It verifies each row in order and
compares the digest of the exact sequence of IDs, translations and
evidence profiles. The 31 controls include exchanging two legal
translations with no change to the histogram. The reader rejects duplicate
JSON fields, including equivalent escaped names.

The scope file lists original IDs outside the Lean drivers. An empty file
alone establishes neither proof replay nor release verification. Use the
driver's `--prove-all` mode under Lake to elaborate the instantiated proofs,
and verify release bytes with their producing toolchain.
