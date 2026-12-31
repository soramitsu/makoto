# OS randomness for Makoto

## Migrate to Makoto 0.2

Add a path dependency on `getrandom`, grant `rand = true` under
`[capabilities]` and declare `uses rand` on callers. Only callers
that also perform I/O need `io`.

`getrandom::fill(&mut bytes)` still returns an `i64` status. Zero
means success. Empty slices succeed without consuming entropy. On a
negative status, discard the contents of the requested slice.

`random_u32()` and `random_u64()` now return `Result<u32, i64>` and
`Result<u64, i64>`. Replace `Some(word)` with `Ok(word)` and handle
`Err(code)` where you handled `None`. The error preserves the host
status in -4095 through -1. Successful words use little-endian byte order.

The contracts check the status range, the empty case and the decoders'
byte order and error propagation. The OS supplies the entropy. The proofs
make no claims about its quality.

## Check the library

Run these commands from this package. The interpreter and
checked native code each get the same eight fixed bytes per example.
Examples describe admitted or forbidden outcomes, so the admitted
error examples can observe a successful draw.

```sh
kamotsu check
kamotsu test --native --world conformance/world.json
kamotsu build --release --unreviewed
kamotsu verify target/release/getrandom.ofuda target/release/getrandom --unreviewed --policy conformance/Kotowari.toml
```

The local verification policy permits only `rand`. The release commands
are a rehearsal without specification approval.

## Compare the native host with Rust

Use a Rust getrandom 0.2, 0.3 or 0.4 build for the same host. The driver
first compares every test and example in the package with the fixed
world above. It then builds a separate executable that calls the real
host without a test world. This probe checks both guard bytes around a
32-byte buffer and compares success and buffer widths with Rust. For
Rust 0.3 and 0.4 it also checks both word operations. Independent OS
draws can produce different values.

```sh
python3 conformance/compare.py --kamotsu /path/to/kamotsu --rust-api 0.4 --rust-rlib /path/to/libgetrandom-HASH.rlib
```

[Apache License 2.0](LICENSE)
