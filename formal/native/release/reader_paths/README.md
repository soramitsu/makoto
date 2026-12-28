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

For the complete proof use the verified UTF-8 and span-writer receipts
from [the release instructions](../../README.md).

    python3 -B formal/native/release/string_results.py --readers "$validator" "$span" "$out"
    python3 -B formal/native/release/string_results.py --lengths "$validator" "$span" "$out"

Both commands replay the prefix dependency, bind to the archived image,
use the signed clause renderer, and compile the dependent Lean modules.
The standalone fixture does not authenticate the package, archive or
imported prefix proof.
