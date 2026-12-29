# Linked container reader execution

Run with a Kamotsu built from this checkout and the repository Lean
toolchain on PATH. The test uses the machine bytes and recorded calls in
the [reader-domain fixture](../reader_domains/fixture.json).

    READER_CALL_CHECK_LEAN=1 sh formal/native/release/reader_calls/test.sh

The interpreter executes the twelve linked reader routines from the
2,810-obligation Norito source built with Makoto revision 3c40b9a8. It
models separate descriptor, iterator, output and stack allocations. A
spilled symbolic word retains the original identity and lane of every
byte. The interpreter checks result padding, register restoration, the
number of prefix calls and all iterator updates. Both possible in-bounds
length comparisons must agree on success. Three absent-prefix cases and
the oversized length must agree on failure.

[The release host](../normal_effects.py) passes the kind index in READERS,
entry PC, prefix PC, UTF-8 validator PC and unmodified instruction bytes.
Each response contains projected rows, covered instruction offsets,
pre-call observations and collection axes. The host checks the exact
arguments requested by the independent tag and span theorem generators.
The [domain checker](../reader_domains/) rescans the complete linked
library and joins each instruction with its observations.

The fixture checks 672 collection rows, 12,792 tag rows including every
other invalid octet, 12 string rows and 36 distinct call observations.
Of 733 one-bit instruction changes, 707 were rejected and 26 left the
projection unchanged. A separate 48-case Text forwarding table comes
from the encoder evaluator. The optional Lean check accepts its original
proof and rejects a changed result. For the linked controls use

    python3 -B formal/native/release/controls/replay.py container "$image" "$core"

These fixtures exercise the interpreter and theorem projection. Complete
release verification also binds the Core, establishes the callees and
checks the generated collection, tag, span and reader-domain modules.

The [tagged reader replay](../../tagged_read/) independently enumerates
all six tag axes and checks the 12,792 projected rows. It also compares
the generated Lean module with a separate interpretation of the checked
ABI, in which the three functions call `get_span`.
