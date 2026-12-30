# Tagged reader ABI

Run with a Kamotsu built from this checkout, jq, xxd and shasum. The
second command uses the Lean toolchain pinned in `formal/lean`.

```sh
sh formal/native/tagged_read/test.sh
TAGGED_READ_CHECK_LEAN=1 sh formal/native/tagged_read/test.sh
```

The [interpreter](src/main.mkt) tracks the input descriptor, cursor,
optional result, saved registers and private stack. A load from symbolic
memory only recovers a word from its own consecutive lanes. A checked
path must call `get_span` with the expected arguments exactly when the
tag requires a payload. Every word must be reached by some path.

[Checked calls](../checked_calls/README.md) binds the Core and extracts
the linked routines for [the proof host](../checked_workers/replay.sh). The executable accepts three commands.

* `checked PACKET TEMPLATE` consumes all three bodies with the same
  `get_span` target and emits [the Lean module](../TaggedRead.lean.inc).
  The [fixture](fixture.json) records the entry PC, target and instruction
  words for each body.
* `control PACKET` runs one checked body over the entire input domain,
  including wrong tags. It prints the three representative tag classes
  used by Lean. The [caller tests](../span_calls.sh) use this mode.
* `project ROWS TEMPLATE` consumes the [release interpreter's](../release/reader_calls/)
  observations. Release readers call `get_prefix` directly. The two
  interpreters have separate instruction and argument decoders.

| Reader | Checked words | Release words | Cases | Lean rows |
| --- | ---: | ---: | ---: | ---: |
| get_tagged | 78 | 87 | 6,396 | 324 |
| read_option | 75 | 87 | 3,198 | 162 |
| read_result | 68 | 83 | 3,198 | 162 |

The 648 representative rows enumerate layout, optionality, cursor versus
end, end versus length, tag in 0 through 2 and callee success. Lean
checks the returned read, call and success bits. The remaining 12,144
rows cover tags 3 through 255 on every in-bounds path. Projection checks
each coordinate and requires the read bit alone on these rows. The test
compares the two Lean modules, checks 18 malformed packets and modes,
rejects four caller edits, and flips the low bit of each of the 221
checked words. It reproduces 214 refusals and seven unchanged tables.
The optional Lean replay also rejects a deliberately changed result.

The checked sample uses Core SHA-256
`0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59`.
Current Clang inlines `get_span` in the default build. To exercise the
out-of-line ABI, a disposable copy of the checked C from `makotoc emit-c`
added `__attribute__((noinline))` to `mk_fn138` (`get_span`) and used
the [normal link flags](../linked_library/flags.txt) with `-mllvm -inline-threshold=550`.
That test image has SHA-256
`c270cdab18db3e34c46a1bcd58afbc902307e19f8cc9ba68d72e4d13810ae702`.
The separate release test uses [archived linked bytes](../release/reader_domains/fixture.hex).
Full release verification additionally checks the source binding, prefix
proof, linked addresses and per-instruction domain coverage.
