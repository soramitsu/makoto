# Continuous Sail packet checks

Run `sh formal/native/reconciliation/sail_packets/test.sh` with a Kamotsu
built from this checkout. The [packet reader](src/main.mkt) consumes
little-endian words. The [host](../vector_continuous.py) supplies three
caller span descriptors and the lengths of eight columns. Both the
command and the independently expected opening include a 97-word
register bank. The reader supplies the stack and poisoned result.
The host appends the same caller bytes and columns to both headers.

The offline replay checks the original fixture's 6,016 prefix bytes,
the 20,069,980-sample profile, the specific error for each of 89 changed
words, and a 33-part plan with 20,069,979 total steps. The final step
count alone cannot detect a shifted checkpoint.

The adapter response and archive fixtures are synthetic. They exercise
the rejection protocol without executing a model. To check the five
malformed packets against a freshly built adapter and six edits against
the full recording, follow the [live commands](../grouped-arm64.md).
Only `MAKOTO_TEST_SAIL_ADAPTER` selects an executable. The archive
mode reads data and changes private copies. The independent encoder for
the second model and the memory alignment check retain their own
control table.
