# Linked ARM64 UTF-8 machine

The [driver](../utf8.sh) freezes a Darwin ARM64 library and its Core. The
[selection](selection.json) binds the validator, private word scanner,
packed block, equality helper, payload wrapper and every specification in
`simdutf8`. The reader resolves the linked functions and the `_memcpy`
import. Three table loads are decoded from the actual initialization
block. The image reader supplies those 48 bytes from immutable `__TEXT`.

Use a Kamotsu built from this checkout. Each linked run needs the Core
that produced the supplied library.

```sh
sh formal/native/utf8_machine/test.sh
sh formal/native/utf8.sh "$checked" "$checked_core"
sh formal/native/utf8.sh "$release" "$release_core" --release
sh formal/native/release/controls.sh utf8 "$checked" "$checked_core"
sh formal/native/release/controls.sh utf8 "$release" "$release_core" --release
```

The [scalar interpreter](src/scalar.mkt) starts with only the live state
for each cutpoint. It uses the [ARM64 flag operations](../../../std/arm64_flags.spec.mkt)
and checks all lead, second-byte and continuation cases. It also runs a
concrete three-byte prefix and a changed non-progressing backedge.

| Cutpoint | Inputs | Observations |
| --- | --- | ---: |
| Lead | 15 possible remaining lengths and every byte | 3,840 |
| Restricted second byte | 51 leads and every byte | 13,056 |
| Continuation | 3 remaining lengths and every byte | 768 |

The [SIMD interpreter](src/lanes.mkt) checks the 64-byte ASCII skip, the
initial state, all 65,536 table pairs, the 16-byte loop and the final
zero-padded tail. Each input, history and error byte is independent.
The public high-bit witness needs only the reduction on all ones. Its
private counterpart and both symbolic scans require the two exact loads.
The [scanner comparison](src/main.mkt) checks the relocation of every
branch and table address between the public and private implementations.

The portable fixture checks 169 reached validator words and ten wrapper
words in both layouts, plus 177 scanner words in the checked image and
176 in the release image. It compares the 48,432-byte observation stream
and exact progress witness with the previous independent interpreter.
The 62 refusal cases include the 50 shared word edits and four private
scanner changes. The two linked control commands re-read each edited
library before checking it.

The result assumes stable mapped input, a valid private stack and a
returning ABI-conforming `memcpy`. The scanner also requires ordered
in-bounds endpoints. The [signed result proof](../release/utf8_paths/)
consumes the observed rows, and the [progress proof](../release/utf8_bounds/)
uses the concrete branch witnesses. Both have separate Lean checks.
