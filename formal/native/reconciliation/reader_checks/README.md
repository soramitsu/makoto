# Decoder and runtime controls

Use a Kamotsu built from this checkout. The first command accepts a
built checker as an optional argument and runs synthetic fixtures
without Python or Lean. The other commands exercise the existing
source readers and need jq. The primitive checks with a no-fold model
also need Z3 5.5.0.

```sh
d=formal/native/reconciliation
sh "$d/reader_checks/test.sh"
sh "$d/decode_bodies.sh" --reader-controls
sh "$d/decode_bodies.sh" --primitive-controls
```

[The driver](src/main.mkt) plans four signed offsets and 30 refusal
cases. [The observer](../body_observations/controls.sh) reads both grammars and
tries the generated C edits, overlapping guards and changed bundles.
It also checks the file reader with an oversized file, a symlink and
a FIFO. Failed source digests must stop processing before JSON decoding.
Set `LEAN_BIN` for six kernel examples and three false propositions.
Set `MAKOTO_TEST_CORRESPONDENCE` for the [archived run](../decode-bodies.md),
including seven changed source bytes and an overlapping module.

The `nofold` command authenticates the complete model before returning
its helper symbols and scratch-cell counts. `helper-edits` applies the
six edits to the unchanged source inputs. A missing anchor is an error.
The primitive checks first require the ordinary reader to reject
the additional helpers. The independent C token comparison checks
both emitted definitions against the Makoto references. The native
runtime check binds the zero initializer, integer conversion and
`UNIT` to the expected source. With `MAKOTO_PRIOR` and `MAKOTO_NOFOLD_C`
from the [compiler run](../runtime-reads.md), the observer also
exercises the authenticated no-fold scope, its argument restrictions
and restoration after normal return and after an exception.

The Python driver used one context for the decoder and the executor. The
native commands take the scope as an argument, so the observer tries the
ordinary scope again after every no-fold run. The migration comparison
used a private model digest, staged reference helpers and the normal
execution and token readers. Both versions matched on the six reference
edits, six modeled live edits, nested contexts, changed input and
exceptional return. The complete upstream model is
still required to reproduce the authenticated no-fold run.
