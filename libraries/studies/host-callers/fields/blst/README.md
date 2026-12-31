# BLS min-pk comparison

Run `python3 -B ../check.py --package blst --controls` from this directory
with Python 3.11 or newer and a C11 compiler. The [runner](../check.py)
first checks the complete trial. Three tests still have open assertions
and are exercised separately at runtime. Only the [isolated package](../README.md)
can emit C and build a local release.

To repeat just the C comparison, supply the generated library JSON and
release Core from the same isolated package. Set `BLST` to that package
directory and run

```sh
set -eu
work=$(mktemp -d)
makotoc emit-c --library-json "$BLST" > "$work/lib.json"
python3 -B check.py --library-json "$work/lib.json" --core "$BLST/target/release/blst"
```

Use `--cc /path/to/cc` to choose the compiler. The check builds a temporary
shared library, calls all eight public functions and emits a JSON count by
category. A mismatch fails the run. No Cargo build or network access is
needed. The C source is compiled and loaded into this process, so use
artifacts generated locally by the compiler.

## What the check covers

- The Rust reference supplies 205 key decisions and 83 common-message
  aggregate decisions. The latter include 41 consensus vectors, six rejection
  cases and 36 cases generated for committees of one through 31 members.
  The generator checks Rust against the recorded consensus decisions.
- Additional Rust signatures exercise messages of 0 through 1,025 bytes,
  augmentation, prefixes and domain tags on both sides of the 255-byte
  threshold. Group tests cover repeated signers across different digests,
  21 distinct groups, malformed lengths and unused suffixes. The Makoto
  contract rejects a repeated signer in one group, repeated digests and
  identity group sums even when the pairing equation holds.
- A 31-key roster checks insertion order, independently decoded coordinates,
  refusal without state changes, each bitmap width and sparse selection.
  Invalid high bits in a stored digit must be rejected before narrowing.
- Test adapters appended to the emitted C use the Core function indices to
  call private arithmetic routines. Python recomputes the prime from the
  curve parameter, checks 7,377 operand pairs per base-field operation and
  compares the degree-12 extension with polynomials modulo
  `w^12 - 2w^6 + 2`. This checks multiplication, squaring and both
  Frobenius maps. Python also checks all 193 valid offsets into four wide
  inputs and compares SHA-256 message expansion with `hashlib`.

These are finite execution checks. They do not prove the cryptographic
implementation or extend the native proof coverage. Committee authentication
and proof-of-possession admission belong to the caller.

## Rebuild the reference fixtures

Use `conformance` from the [pinned blst source](../../../../export-sources.toml)
at `3a267e71109ef71233c265c1866b9a0476d32690`. The consensus vectors in
`fixtures.json` come from ethereum/bls12-381-tests v0.1.2,
`89ff3a86f1a9b89a555495f7535c853cda589320`, under CC0-1.0 as recorded in
`conformance/vectors/NOTICE`. Generated signatures use deterministic public
test inputs. The 31 roster keys, nine single signatures and ten group
signatures are archived in `fixtures.json`. They came from `blst` 0.3.17
through a generator that revision `7d15a0616` still holds as
`libraries/studies/host-callers/fields/blst/extra.rs`. The generator below
takes them from the archive after checking its SHA-256. It recomputes all
the key and aggregate decisions with the pinned external reference. The
included Cargo lock keeps `blst` at 0.3.17 and differs
from the pinned lock only in the build tools `cc` (1.13.0) and
`find-msvc-tools` (0.1.17), which were available offline.

With those crates cached, run

```sh
set -eu
ref=$(mktemp -d)
src="$BLST/conformance"
cp "$src/Cargo.toml" "$src/reference.rs" Cargo.lock "$ref/"
cargo build --manifest-path "$ref/Cargo.toml" --target-dir "$ref/target" \
    --release --offline --locked
python3 -B generate.py --conformance "$src" \
    --reference "$ref/target/release/bls-reference" \
    --archive fixtures.json --output "$ref/fixtures.json"
cmp fixtures.json "$ref/fixtures.json"
```

`check.py` verifies the fixture SHA-256 before loading any vectors.
