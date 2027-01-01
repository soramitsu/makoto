# BLS min-pk comparison

The [runner](../check.sh) with `blst` checks the complete trial, the
[isolated package](../README.md) and this comparison. Three tests still have
open assertions. They are exercised at runtime only.

To repeat just the comparison, set `BLST` to the trial export of `blst`, with
`sha2` beside it, and `BIN` to the Makoto tools. From this directory run

```sh
sh compare.sh "$BLST"
```

The [script](compare.sh) runs the seven original tests, calls all eight public
functions and emits a JSON count by category. A mismatch fails the run. The
default build [leaves out](../../plain.awk) the contracts and loop invariants
of the scratch copy, as a release does. With `CHECKED=1` it evaluates them,
except that the postcondition of SHA-2's `update` skips calls with more than
1,000 bytes and its loop invariant the bytes after those. A recursive model
can go [1,024 levels](../../../../../toolchain/README.md) deep, and that one
needs a level for each byte. `SANITIZE=1` adds the address and undefined
behavior sanitizers.

## What the check covers

- The Rust reference supplies 205 key decisions and 83 common-message
  aggregate decisions. The latter include 41 consensus vectors, six rejection
  cases and 36 cases generated for committees of one through 31 members.
  The generator checks Rust against the recorded consensus decisions. No key
  is wrong only in its infinity flag. The contract of `decompress_key` covers
  that flag, and one of the [source edits](controls.tsv) removes its test.
- Additional Rust signatures exercise messages of 0 through 1,025 bytes,
  augmentation, prefixes and domain tags on both sides of the 255-byte
  threshold. Group tests cover repeated signers across different digests,
  21 distinct groups, malformed lengths and unused suffixes. The Makoto
  contract rejects a repeated signer in one group, repeated digests and
  identity group sums even when the pairing equation holds.
- A 31-key roster checks insertion order, independently decoded coordinates,
  refusal without state changes, each bitmap width and sparse selection.
  Invalid high bits in a stored digit must be rejected before narrowing.
- [Accessors](access.mkt) appended to the scratch copy call private
  arithmetic routines. The [reference](reference.mkt) recomputes the prime
  from the curve parameter, checks 7,377 operand pairs per base-field
  operation with exact integers and compares the degree-12 extension with
  polynomials modulo `w^12 - 2w^6 + 2`. This checks multiplication, squaring
  and both Frobenius maps. It also checks all 193 valid offsets into four wide
  inputs and compares SHA-256 message expansion with the standard library. The
  random operands are those of the earlier Python tool.

These are finite execution checks. They do not prove the cryptographic
implementation or extend the native proof coverage. Committee authentication
and proof-of-possession admission belong to the caller.

## Reference fixtures

[fixtures.json](fixtures.json) holds the reference vectors. Its SHA-256 is
`168d6d7bdeb87d3b91c4887dbb5e62d8bbdffbe58a43f87307bfc5f4a1d4c6a8`. They
come from two sources, neither of which uses the Makoto code.

* The consensus vectors are from ethereum/bls12-381-tests v0.1.2,
  `89ff3a86f1a9b89a555495f7535c853cda589320`, under CC0-1.0 as recorded in
  `conformance/vectors/NOTICE` of the [pinned blst source](../../../../export-sources.toml)
  at `3a267e71109ef71233c265c1866b9a0476d32690`.
* The generated signatures use deterministic public test inputs. The `blst`
  crate 0.3.17 produced and verified them, through `conformance/reference.rs`
  of the same source and `extra.rs` in this directory.

`extra.rs`, `generate.py` and their Cargo lock are in the history at
revision `924fb0a69`.

`compare.mkt` verifies the fixture SHA-256 before loading any vectors.
