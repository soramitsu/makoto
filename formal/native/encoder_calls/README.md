# Encoder call ABI

The [register interpreter](src/machine.mkt) tracks symbolic positions,
descriptor copies, saved registers and incoming values through the
linked calls. Distinct mutable loans keep each output separate from the
Writer and its private frame. The only enumerated inputs are three
layouts and the failed, compact, success and operation-specific flags.
The interpreter checks the incoming call registers before clobbering
volatile state. Every path must return within 72 instructions and the
union of the 48 traces must visit every word of the routine.

[The checked fixture](fixture.json) contains all six functions from
`4d8e76ab22fe2a167adec69891439d11c78b2c6aad6b765f78b45d9c84a44a44`.
This image used checked C from `makotoc emit-c`, the
[normal link flags](../linked_library/flags.txt) and Clang's
`-mllvm -inline-threshold=160` with Core SHA-256
`0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59`.
The default compiler on this host inlines the signed writer and falls
outside this interpreter's supported shapes.

| Function | Words | Target |
| --- | ---: | --- |
| advance | 19 | No call |
| write_bool | 24 | No call |
| write_length | 47 | payload::put_prefix |
| write_count | 38 | payload::put_prefix |
| write_text | 47 | text::write |
| write_signed | 36 | payload::write_signed |

Run with a Kamotsu built from this checkout, jq and shasum. The optional
Lean pass uses the pinned version from `formal/lean`.

```sh
sh formal/native/encoder_calls/test.sh
ENCODER_CALLS_CHECK_LEAN=1 sh formal/native/encoder_calls/test.sh
```

With one routine in the input's `routines` array and no other argument,
the executable prints its 48 observations. Supplying
[the Lean template](../EncoderCalls.lean.inc) as the second argument
requires all six functions in the order above. The executable emits the
complete table and its statement. [Checked calls](../checked_calls/README.md)
binds the Core and linked addresses. [The host](../checked_workers/replay.sh)
submits the generated module to Lean and leanchecker.

The test checks the exact Lean module, ten malformed inputs and seven
linked caller changes. Flipping the low bit of each of the 211 words
separately reproduces 201 refusals and ten unchanged observation tables.
It also uses the [release Text words](../release/writer_trace/image.json)
to check the [24 forwarding observations and eight rejection
diagnostics](text.json) retained by the independent
[release proof](../release/span_writer_result.sh). This interpreter and
[the other Text observer](../release/writer_trace/src/main.mkt) share no
instruction semantics.
