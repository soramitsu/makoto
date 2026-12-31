# getrandom: native-check port notes

Pin `9ad28eac`. Branch `fix/native-check`. First commit applies
`../patches/getrandom-9ad28eac-services.patch` (the services patch, which
replaces the release patch). Cumulative diff:
`../patches/getrandom-9ad28eac-port.patch`.

## Status

Toolchain: `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.

| Check | Command (from `libraries/`) | Result |
|---|---|---|
| proofs | `$K --package getrandom check` | passed: 100 obligations (makoto-linear/4), 10 examples |
| native | `$K --package getrandom test --native --world getrandom/conformance/world.json` | 12 agree with the interpreter, 0 disagree, exit 0 |
| 0.2 consumer | `libraries/base64/target/probe` (`rand = true`, `uses io, rand`) | fills 16 bytes and draws a `u64` from the OS |

At the pin, `check` failed with U0006 (`os_random` is not a 0.1 operation).
The services patch makes it a 0.2 package with `rand = true`. This lane
added only these notes.

## Public API

* `fill(out: &mut [u8]) -> i64 uses rand`: `-4095 <= result <= 0`; an
  empty buffer returns 0 without asking the OS.
* `random_u32() -> Result<u32, i64>` and `random_u64() -> Result<u64, i64>`
  (`uses rand`): `Err(code)` carries the OS code, `-4095 <= code < 0`.

The pinned 0.1 sources returned `Option<u32>`/`Option<u64>`; the change to
`Result` comes from the catalog services patch, not from this lane.

## Entropy failure is reported, never ignored

* `fill` returns the status of `os_random(out, out.len())` unchanged. The
  runtime (`crates/makoto-cgen/src/host_io.c`, `mk_os_random`) uses
  `arc4random_buf` on macOS, which cannot fail, and `getrandom(2)` on Linux,
  retrying on `EINTR` and returning `-errno` on any other error; `n > cap`
  returns `-EINVAL`, which cannot happen here because `n == out.len()`.
* `random_u32`/`random_u64` pass the status to private `decode_u32`/
  `decode_u64`, whose proved contracts say `Ok` only when the status is 0
  and `Err(code)` with `code == status < 0` otherwise. The examples
  `random_u32() == Err(-1)` and `random_u64() == Err(-1)` are admitted by
  the contracts, so a failure is representable at every call site.
* Not tested at run time: the world file (`--world`) can supply random
  bytes but cannot inject an OS error (an exhausted `random_hex` makes the
  run inconclusive), and the macOS source never fails. The failure path is
  covered by the proofs only.
* Makoto has no `#[must_use]`. A caller can discard `fill`'s status; the
  `Result` of `random_u32`/`random_u64` must be matched to reach the value.
  Service code should prefer those two, or check `fill(..) == 0` before
  using the buffer.

## Missing compared with Rust getrandom 0.2/0.3

`getrandom_uninit`, custom backends, `Error` with descriptions. Only the OS
source is used.
