# Signed Core statements

The Makoto renderer takes a mode and one compact, key-sorted Core file.
A successful invocation emits the Lean source. Unknown terms and
unsupported binding shapes fail before any source is written.

| Modes | Projection |
| --- | --- |
| `strings`, `lengths`, `spans`, `tagged` | Public reader and payload match clauses |
| `start`, `seal` | Encoder definitions, with an optional third argument pinning the function index used by the linked machine projection |
| `assign`, `assign-control` | Four `text::assign` postconditions with an optional function index, then the lowered length limit in the first clause |
| `header`, `word`, `public` | Frame writer clauses |
| `header-readers`, `open-reader` | Both public header option matches and the frame reader at the supplied Core function index |
| `span-write`, `text-write`, `write_bytes`, `write_field` | Span, text and payload writer clauses |
| `header-body`, `word-body` | Ordered stores of the typed frame writer bodies |

The [span writer driver](../span_writer_result.sh)
passes the same typed Core as the machine check. The encoder's two
definitions use different binders. Payload matches preserve the order of
the Some and None branches. Public readers compare the actual three-way
layout discriminant. The tagged and string wrappers use their decoded
Boolean parameter. The consuming release drivers compile the resulting
statements and their machine proofs.

The [store translator](src/header.mkt) follows locals, bounds checks,
assignments, counted loops and the call to `write_word` in the same Core.
Each write takes the previous observed byte as its fallback. The
[wire model](../header_writer_model.lean.inc) supplies an independent
definition of the expected byte.

To replay the fixed regression, pass the archived optimized Norito Core
to `formal/native/release/signed/test.sh library.core.json [checker]` from
the repository root. The test compares 19 original Lean outputs, rejects
52 malformed variants and checks six changed terms. Set
`SIGNED_CHECK_LEAN=1` with Lean 4.30 on the path to prove the original
store effect and the disagreement after changing the first magic byte.
Without a prebuilt checker, set `KAMOTSU` to a compiler with this checkout's
embedded standard library. For this test jq must preserve integer literals
when sorting keys.

The renderer reads up to 64 MiB, limits recursion to 128 expression
nodes on a path and accepts up to 256 arguments or clauses per list.
The store translator allows 256 local slots, 256 statements per block,
1,024 stores and 65,536 bytes per local expression.

The reference Core file has SHA-256 `0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59`.
