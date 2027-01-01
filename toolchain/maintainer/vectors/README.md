# Library vectors in Makoto

From a checkout with a bootstrapped tool directory and a
[fresh local catalog](../README.md), run

```sh
BIN=target/toolchain sh toolchain/maintainer/vectors.sh "$CATALOG"
```

Use the directory containing `blake3/Kamotsu.toml` and the other exports.
The script copies ten trees into a fresh temporary directory, including
the `hex` dependency of `percent_encoding`. It verifies their published
tree hashes before compiling any program. The originals stay unchanged.

Each temporary package is frozen and read back using `makoto-package`.
Both `makoto-seed` and `makoto-checked` compile that same input. The models,
vector generators and library calls are Makoto. The runner uses a POSIX
shell, standard file utilities, and a C11 compiler (`CC`, default `cc`).
Choose a `TMPDIR` with room for the 32 MiB publication cases, hard links
and symbolic links. No network, Rust, Cargo or Python is needed.

| Package | What each build checks |
| --- | --- |
| `arrayvec` | All 2,002 operations at capacities 0, 1, 3, 47, 48, 96 and 1,488. Check status, returned value, length and every initialized byte. Reject a truncated stream, an incorrect result and a changed byte. |
| `blake3` | Eleven published unkeyed answers plus the two published digest answers for 2,048 bytes of derived output from inputs of lengths 0 and 3,073. |
| `byteorder` | 128 signed and unsigned read/write cases over all widths from one through eight, both orders and all surrounding bytes. |
| `getrandom` | The exported 0.1 host probe successfully exercises zero, 32 and 65,535 byte fills and both integer widths. |
| `memchr` | Eight first/last positions for each of 256 byte seeds, including four-byte substring searches. |
| `percent_encoding` | Six sets over every byte, mixed malformed and valid escapes, and every possible high and low digit. |
| `subtle` | Four results for each of 66,648 records, including all byte pairs, changed tags and out-of-range slices. Both readers refuse a short record. |
| `tempfile` | Seven successful publications up to 32 MiB with exact bytes and mode 0600, nine refusal cases including equal paths, and exactly one winner in an eight-writer race. |
| `zeroize` | All 5,072 output lines for the published 16 sizes, including both boundary bytes. The adapter accepts unsigned decimal lengths through 65,533 with at most 64 digits. It also checks this upper limit and rejects malformed or oversized arguments. |

The original `byteorder`, `memchr`, `percent_encoding` and `tempfile`
conformance packages and `getrandom/conformance/host.mkt` run unchanged.
For `arrayvec` and `subtle`, the separate adapters exercise the original
library APIs using the reference programs' binary record layouts. The
`subtle` adapter consumes unframed 37-byte records in one stream. The
input pins cover trees containing just the file `cases`. The 2,465,976-byte
`subtle` stream matches the published generator. The 148,426-byte
`arrayvec` stream was cross-checked against a separate byte-list model
of the published steps. BLAKE3 answers come from `conformance/vectors.txt`
and the two reference arrays in
`rust_derive_key_and_extended_output_for_empty_and_tree_inputs`.

These are functional checks against fixed answers and independent models.
They give no source proof, timing guarantee, entropy measurement or
assurance about retained stores after the last observable wipe. The
branching models operate on public test data only.
