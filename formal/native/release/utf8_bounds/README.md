# Linked UTF-8 instruction bounds

The [driver](../utf8_progress.sh) runs the [independent interpreter](../../utf8_machine/)
for scalar and SIMD semantics, including concrete inputs for the changed
branches. Makoto builds the rank tables and renders 18 Lean modules.
The [archive checker](src/archive.mkt) selects the module order, hashes
the original proof sources and records the linked image in every report.
It checks the public validator's receipt, vector decoder and scalar model
before compiling a private scanner. The [Text import proof](../text_calls/README.md)
uses the same archive checker and binds its report to the observed Core.
The pinned Lean decoders check the proposed rows against the linked words.
Each theorem also goes through `leanchecker`.

Use a Kamotsu built from this checkout and the Lean toolchain pinned by
`formal/lean`. From the repository root run

```sh
UTF8_BOUNDS_CHECK_LEAN=1 formal/native/release/utf8_bounds/test.sh
sh formal/native/release/utf8_progress.sh --mode complete \
    --image "$IMAGE" --core "$CORE" --out "$PUBLIC"
sh formal/native/release/utf8_progress.sh --mode words \
    --image "$IMAGE" --core "$CORE" --utf8 "$PUBLIC" --out "$PRIVATE"
```

`complete` replays the public vector and scalar parts and joins them to
the payload wrapper. Use `--mode vector` (the default) or `--mode scalar`
to replay either part separately. For `words`, `--vector DIR` and
`--scalar DIR` select the corresponding public proof directories if
they are outside `$PUBLIC`. The private check regenerates the public
vector proof and compares the scalar model before importing either.

| Entry | Vector rows | Scalar states | Maximum nonempty tail | Instruction bound |
| --- | ---: | ---: | ---: | --- |
| `simdutf8::valid_utf8` | 100 | 2,455 | 297 | `88 * (end - start) + 404` |
| `payload::valid_utf8` | | | | Public bound plus 10 |
| `simdutf8::utf8_words` | 108 | 2,792 | 300 | `90 * (end - start) + 405` |

The public validator checks arbitrary 64-bit slice bounds. The private
scanner assumes a valid input span. Both rely on readable slice memory,
a private stack and a returning memcpy in its checked short-tail domain.

The [scalar search](src/tail.mkt) starts with each possible short count,
follows both outcomes of byte-dependent branches, and rejects cycles,
counter underflow and scores too large for the 10-bit fields. The
[vector search](src/vector.mkt) computes count intervals, removes edges
ranked by a strict decrease in count, then assigns credits to the
remaining acyclic graph. After memcpy the count can have any value.
Only straight-line return paths that ignore it are accepted there.

The fixture script accepts an optional prebuilt checker. Its four
captured inputs exercise the native `scalar`, `vector`, `complete` and
`words` modes. It compares each full packet with the original linked
proof sources and report fields, rejects 29 instruction changes and
eight stale report fields, and can replay all the generated modules.
The image commands also run the independent interpreter and bind the
reports to the actual image and proof files.

The local fixture also checks the ordered modules and receipt links for
all five modes. It compares every scalar certificate digest with its exact
source and rejects nine inconsistent archives or argument lists.

## Driver fixture

```sh
sh formal/native/release/utf8_bounds/drivers.sh
```

This runs all five modes on [a small image and Core](fixture/) and
compares the 29 generated modules and reports with
[recorded digests](fixture/outputs.sha256) from the Python driver that
the shell version replaced. The image holds the seven routines in
[selection.json](selection.json) at their linked addresses. The other
functions contain padding. It is a model of the release library and not
an archived build. The script also requires a refusal for six changed
images, two stale receipts and wrong arguments.

Lean is replaced by a recorder in this test, so it says nothing about the
theorems. Set `UTF8_BOUNDS_CHECK_LEAN=1` to replay them with the pinned
toolchain. The checkers come from `KAMOTSU`, or from the `MAKOTO_*`
variables read by [the driver](../utf8_progress.sh).
