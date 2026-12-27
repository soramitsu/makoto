# Linked diagnostic proof generation

[The diagnostic audit](../faults/verify.py) matches the image's messages
against certified Core spans. Its adapter sends the linked function table,
machine bytes and decoded prefix decisions to [Makoto](src/main.mkt).
Keep the production and release verifiers on their respective source
revisions. Build this tool with a Kamotsu that carries the current standard
library.

The checker takes four paths, in this order.

1. [The reviewed profile](windows.json) contains the 27 Core fingerprints,
   reporting domains and ordered 26 proof windows. A site can belong to
   an inlined callee. The prefix writer has an interior diagnostic before
   the last two blocks. The header proof selects five sites by name and
   reports them in source order.
2. The observation JSON has a `functions` map from qualified names to
   `[address, Core index, fingerprint, byte offset, byte count, sites]`.
   Each site is `[obligation ID, address]` in increasing address order.
   The `symbols` map contains the linked helper and Darwin stubs. The
   `actions` table carries the independent prefix reader's ten rows of
   256 byte decisions.
3. The byte buffer holds the corresponding function bodies. Each instruction
   is a little-endian 32-bit word.
4. The template JSON maps the stem of each [Lean input](templates) to its
   contents. The adapter and the proof inventories bind the actual template
   files, profile and Makoto sources.

On success the tool returns a JSON array in proof order. The adapter joins
the `lean` fields with the other proof families and retains the remaining
fields as evidence. The formatter and UTF checks compute candidate sets of
reachable program counters. The Lean models decode their edges independently.
The host runs Lean and leanchecker on the complete candidate and checks that
the union of the guard families covers the diagnostic blocks.

Run `formal/native/diagnostics/test.sh` to check the 26 rows, 58 reported
addresses and twelve rejection controls. The test uses fixed synthetic bytes
and prefix decisions. It exercises generation only. Use the matching signed
Norito image, Core and Ofuda for a machine proof.
