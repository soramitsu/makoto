# Binding native coverage to the linked packages

From the repository root, select a Kamotsu built from the reviewed
checkout. Use one executable for all three reports and their comparison.

```sh
k=$(command -v kamotsu)
out=$(mktemp -d)
"$k" --package std/text proof-coverage --report "$out/text.json"
"$k" --package std/collections proof-coverage --report "$out/collections.json"
"$k" --package examples/0.2/kvstore proof-coverage --report "$out/kvstore.json"
KAMOTSU="$k" python3 -B formal/lean/audit/NativeProof/linked_library_coverage.py \
    --kamotsu "$k" --text "$out/text.json" --collections "$out/collections.json" \
    --kvstore "$out/kvstore.json" --report-controls --remaining "$out/remaining.tsv"
```

The [schema reader](../evidence_schema/README.md) supplies the accepted
translation names by checking the Rust definitions and dispatch. The
coverage reader orders the supplied paths by source filename, assigns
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
