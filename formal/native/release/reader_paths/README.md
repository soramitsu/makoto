# Linked field, byte, length and count readers

From the repository root, test a temporary copy with a Kamotsu built
from this checkout. Set READER_CHECK_LEAN=1 to compile the independent
mode and physical result lemmas. Pass a built reader_paths executable
as the first argument to use it directly.

    sh formal/native/release/reader_paths/test.sh
    READER_CHECK_LEAN=1 sh formal/native/release/reader_paths/test.sh /path/to/reader_paths

The fixture contains all 101 ARM64 instructions of the private span reader
and two public entry points, plus the six forwarding instructions for the
length and count readers. The interpreter follows 36 cases per span routine
over layout, private mode, prefix presence and the comparison of the prefix
value with remaining room. It checks call targets, volatile register loss,
saved registers, private stack accesses and all 24 result bytes. The two
short wrappers decode the comparison, condition and linked tail branch.

The fixture compares generated Lean sources and mutation reports to hashes
of the previous implementation's output, then checks 293 single-bit edits.
The source controls here use Core fragments with locations and types elided.
The three files in fixtures/ are pre-rendered signed clauses after those
edits. The archive check below uses full Core and regenerates those clauses.

The fixture also packs the words into an image with explicit byte ranges,
then checks the same Lean and mutation output through `linked-spans` and
`linked-lengths`. Both commands recover the target and instruction words
from the linked ranges and hash each retained body for the receipt.
`change-spans`, `change-length` and `change-count` verify the selected
Core names before changing their clauses. The `prefix` command requires
the same image digest and checks that the number of reached and excluded
words agrees with the imported prefix receipt.

For the complete proof use the verified UTF-8 and span-writer receipts
from [the release instructions](../../README.md).

    bash formal/native/release/string_results.sh --readers "$validator" "$span" "$out"
    bash formal/native/release/string_results.sh --lengths "$validator" "$span" "$out"

Both commands replay the prefix dependency, bind to the archived image,
use the signed clause renderer, and compile the dependent Lean modules.
The standalone fixture does not authenticate the package, archive or
imported prefix proof.
