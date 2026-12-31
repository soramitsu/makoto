# Linked reconciliation proof sources

Run `formal/native/reconciliation/projection/test.sh` from the repository
root with a current Kamotsu, jq and shasum. The small test exercises the
selector, a regular block, the store continuation, image paging and the
989-word coverage calculation. It also checks that an unsigned input
cannot produce the pinned batch or any linked mutations.

The [residual audit](../residual_verify.sh) supplies the 989 words as
3,956 little-endian bytes. [blocks.json](blocks.json) lists half-open word
intervals and branch cuts. The scalar projection covers 378 words, the
selector 578 and the remaining pointer and ABI instructions 33. Count
shared scalar exits once in the total. The entry, regular, mixed and
checked projections contain 116, 61, 105 and 137 words respectively.

The [residual driver](src/residual.mkt) compares all four measured
selector programs and reduction trees. The [row reader](../adaptive_rows.sh)
checks the Core bytes used by the [independent CPU](../batch_machine/README.md)
and binds the selector graph, diagnostics for three changed words, and
proofs for the fast rows. The driver checks the released Core identity
before calling the existing selector and row readers. It verifies four
batch modules on top of the Delta induction, then 20 modules for the
selected 989-word image. Use `--selector-only` for the three selector
modules or `--batch-only` for the induction and batch proofs.
`PYTHON` selects the interpreter with the independent solver libraries.

[Module staging](src/projects.mkt) preserves import order. It creates
files exclusively, compares fresh sources byte for byte after Lean
and leanchecker finish and rejects missing, unexpected or reordered
axiom reports. The command-line regression exercises the Core binding,
module order, transcribed logs, page generation and altered sources.
The archive commands in the [replay guide](../README.md) also check the
original image and released program identities.

The [linked audit](../linked_verify.sh) supplies the full Mach-O bytes,
the actual Lean definitions and the [rewrite table](stores.json). The
[image generator](src/image.mkt) checks the batch at offset `0x449d0`,
emits a balanced lookup over 4 KiB pages and reads back the serialized
hexadecimal bytes. The [graph generator](src/graph.mkt) walks both branch
arms before emitting the caller. It treats the three loop heads as cuts.
Cycles outside those cuts, uncovered instructions, invalid destinations
and changes to the vector summary prevent generation.

The [native driver](src/linked.mkt) compares the batch SHA-256 and Lean
version against the prerequisite residual proof. The four independent
groups contain 4, 6, 8 and 5 modules. The final group depends on all four.
After Lean and leanchecker finish, the driver regenerates the 61 sources,
checks the bytes on disk and requires 172 named axiom reports in order.
It binds the new `linked.json` to the bytes of `residual.json`. The
[reproduction instructions](../README.md) use a fresh output directory.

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
