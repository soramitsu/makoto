# Return index

The Makoto checker reads the sorted return graph names, the original
paths grouped by decoder and the ordered call labels. It verifies each
decoder ordinal and execution target before assigning the exit ticket.
Two calls share a ticket only when their normal operations and their
pending operations or unchecked destination agree.

The completion stage in the [archive host](../operand_proofs.py) also
rebuilds the original return summaries with the independent
[return reader](../decoder_exits/README.md). It compares the complete parent
module with the pinned bytes before proof replay. See the
[reproduction instructions](../inner-paths.md#reproduction).

Run the synthetic comparison from the repository root with jq, shasum
and a matching Kamotsu and makotoc.

~~~sh
sh formal/native/reconciliation/exit_index/test.sh
~~~

The reference digest covers 872 support functions, 3,909 decoders,
11,235 labels, 261 distinct summaries and 398 unchecked transfers.
The fixture interleaves calls from different decoders. The negative
cases alter names, coverage, local ordinals, targets and operations.
