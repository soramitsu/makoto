# Symbolic batch machine

This library runs the linked ARM64 batch over the terms of [`solver_terms`](../solver_terms/README.md). The list of instruction words is the only program. No assembly text and no offset of a source loop takes part. Only an initialized register, stack slot or flag can be read. Pointers name the descriptors, the data columns, the stack and the totals, so an address never becomes a number.

- `batch_words` builds the short terms that the other modules share. A literal comes first in an equality, as in the recorded graphs.
- `batch_machine` has the machine state and `step`, which executes one word. An unknown word, an unaligned or uninitialized slot, a branch on a pointer and a write outside the frame are refusals. `reason` holds the text.
- `batch_model` has the independent side: the row decision, the two sums of 65 and 129 bits, the published totals, the [frame sizes and loop heads](src/batch_model.mkt) of the three known batches and the live locations at each head. `obligations` lists the claims for one path between two cuts.
- `batch_routes` walks every path from a cut to a loop head or a return. It counts paths in the order of the archived certificates.

The library decides nothing. [`batch_paths`](../batch_paths/README.md) prints its claims for a solver. `row_step` and the invariants are the specification of the proof, and `step` is the trusted lift of the instructions. Both must stay independent of the readers that they check, such as [`batch_walk`](../batch_walk) and [`batch_adapter`](../batch_adapter).

A batch has 989, 1,001 or 1,008 words. For another batch, add its frame and heads to `layout` and its live locations to `invariant_at`, and then prove all paths again.
