# Linked reconciliation proof sources

Run `formal/native/reconciliation/projection/test.sh` from the repository
root with a current Kamotsu, jq and shasum. The small test exercises the
selector, a regular block, the store continuation, image paging and the
989-word coverage calculation. It also checks that an unsigned input
cannot produce the pinned batch or any linked mutations.

The [residual audit](../residual_verify.py) supplies the 989 words as
3,956 little-endian bytes. [blocks.json](blocks.json) lists half-open word
intervals and branch cuts. The scalar projection covers 378 words, the
selector 578 and the remaining pointer and ABI instructions 33. Count
shared scalar exits once in the total. The entry, regular, mixed and
checked projections contain 116, 61, 105 and 137 words respectively.

The [linked audit](../linked_verify.py) supplies the full Mach-O bytes,
the actual Lean definitions and the [rewrite table](stores.json). The
[image generator](src/image.mkt) checks the batch at offset `0x449d0`,
emits a balanced lookup over 4 KiB pages and reads back the serialized
hexadecimal bytes. The [graph generator](src/graph.mkt) walks both branch
arms before emitting the caller. It treats the three loop heads as cuts.
Cycles outside those cuts, uncovered instructions, invalid destinations
and changes to the vector summary prevent generation.

[The catalog](catalog.json) records the ordered module names, namespaces
and printed axioms. Run the [control launcher](../linked_controls.sh) with
`--image FILE --proof DIR --lean-bin DIR` after the direct proof build.
Use only the freshly built local proof directory for Lean imports. The
launcher needs `timeout` or `gtimeout` and gives each Lean process 600 seconds.
The [Makoto checker](src/controls.mkt) reads the unique unpatched function
from the image reader, checks all 11 positive files and stages the 16
edits in [changes.json](changes.json). It checks the originals again before
reporting. Every edit requires exit status 1, an error and its own diagnostic.
The [release procedure](../README.md) requires the corresponding archive,
linked image and trusted Lean installation. The independent caller reader,
kernel replay and leanchecker remain necessary for the linked result.
