# Checked prefix readers

The [Makoto decoder](src/main.mkt) follows AArch64 branch targets and
tracks each accumulator bit as a source digit or a constant. It checks
all 256 octets at each of ten cutpoints, the truncated inputs at the
last nine, exact word coverage, both wrapper calls and the indirect
result layout. [Lean](../LengthRead.lean.inc) independently checks the
observed table against the source transition rules.

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh formal/native/length_read/test.sh
LENGTH_READ_CHECK_LEAN=1 sh formal/native/length_read/test.sh
sh formal/native/length_read.sh "$checked" "$core" --output "$work/reader"
sh formal/native/release/controls.sh length_read "$checked" "$core"
```

The first two commands use jq, xxd and shasum. The Lean command also
uses the toolchain pinned in `formal/lean`. The last two require an image
with the checked layout. The standalone driver snapshots the input
pair, runs the [Core verifier](../core_verify.sh) for
`payload::read_word`, and checks the prefix callers against the same
pair. The Core verifier and its solver prerequisites are still required.

[The image reader](../image/) supplies retained entry addresses and
file ranges. [The Core selector](../core_tables/) binds the [four
functions and three type names](core.json), resolves their callees
and extracts instruction words. The decoder checks the resulting
digest and obtains all call targets from that local selection. The
intermediate records are trusted observations from these tools. Do
not supply a stored selection in place of the image and Core.

| Mode | Input | Output |
| --- | --- | --- |
| `--cli` or `--linked` | Selection and Lean template | Coverage line and Lean source |
| `--decode` | One prefix body with its fixed-width target | Ten rows of 256 decisions |
| `--wrapper` or `--dense` | One wrapper body with its prefix target | Checked word count |
| `--theorem` | Decision rows and Lean template | Lean source, including any altered decisions |

The [fixture](fixture.json) contains the 99-word checked decoder and
two 12-word wrappers. Its Core has SHA-256
`0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59`.
The checked C emitted by `makotoc emit-c` was linked with the [Norito
flags](../linked_library/flags.txt) and `-mllvm -inline-threshold=215`. The resulting
image has SHA-256
`c63c0aac61c2f19a84c110a4444544ee1e9fea2a1dac5d9f9f46a41369d19fff`.
Threshold 110 produced the same transitions. Default inlining and
threshold 160 produced unsupported bodies in both versions.

The fixture compares the Lean source to the separate [release
decoder](../release/prefix_paths/), rejects 123 single-bit changes,
20 linked caller edits, five binding or call edits and 16 malformed
inputs, modes and template changes. Lean also rejects a modified tenth
digit. These are component checks. The release verifier additionally
requires the source receipt and the corresponding release layout.
