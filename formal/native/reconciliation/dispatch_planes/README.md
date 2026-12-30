# Decoder guard columns

Run `sh formal/native/reconciliation/dispatch_planes/test.sh` with the
Kamotsu from this checkout, or pass a built executable as its first
argument. The synthetic test packs 2,815 ordered rows into 64 bit
columns and reads back each bit, including the padding. It compares
the columns and Lean source with fixed reference digests, changes
literal masks, encoding guards and selected indices, and checks that
the synthetic source cannot satisfy the archive digest.

[The dispatch reader](../hidden_sources/README.md) extracts C bodies and binds
the graph indices to the authenticated register and function lists.
The [Makoto reader](src/main.mkt) checks the three non-A64 encoding
paths, then packs 2,812 literal guards and the three mode rows with
`std::bit_fields::column_bytes`. The production `source` command checks
the rendered bytes against the pinned Lean module digest.

With `MAKOTO_TEST_RETAIL_LEAN` and `MAKOTO_TEST_LEAN_BIN` set as in
[the retail replay](../grouped-arm64.md), the test also asks Lean to
decide the first exclusion for the recorded fetch and a changed word.
Without these inputs the test exercises only the synthetic projection.
